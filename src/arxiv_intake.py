"""Fetch public arXiv revision metadata for number theory via OAI-PMH.

Use one connection, a pause of at least four seconds between requests and
the server's resumption tokens. Dates select metadata changes, not just
first submissions. Keep XML in the local working directory only.
"""
from __future__ import annotations
import argparse
from datetime import date
from email.utils import parsedate_to_datetime
import gzip
import hashlib
import json
import logging
from pathlib import Path
import re
import time
from xml.etree import ElementTree as ET

SERVICE='https://oaipmh.arxiv.org/oai'
TOPICS={
    'twins': r'\btwin[ -]*primes?\b|\bprime[- ]twins?\b|(?:pairs? of primes|prime[- ]pairs?).{0,62}(?:fixed (?:even )?(?:shift|gap|difference)|distance (?:two|2))',
    'shifted': r'\bshifted primes?|chen.{0,5}(?:theorem|method|sieve|primes?)|(?:p|q)\s*[+-]\s*2\b.{0,45}(?:primes?|factors?)|almost.{0,7}twin|twin.{0,7}almost',
    'ferm':r'pseudo[- ]?primes?|carmichael numbers?|fermat.{0,24}(?:probable prime|primality|witness|test)|multipl[a-z]* order.{0,48}(?:modulo|prime)',
    'sieve':r'(?:(?:linear|weighted|parity|asymptotic|dimension two|selberg|larger|lower bound) siev|parity (?:barrier|problem|obstruction)|prime[- ]producing siev|sieve (?:weights|parity|lower bound|upper bound))',
    'sign':r'\bchowla|(?:m.bi(us|ü?s)|liouville|multiplicative function).{0,50}(?:correlation|shifted primes?)|(?:correlat|shifted primes?).{0,53}(?:m.bius|liouville|multiplicative function)',
    'distribution':r'bombieri.{1,6}vinogradov|elliott.{1,6}halberstam|distribution of primes in arithmetic progressions|primes in large (?:arithmetic progressions|moduli)|level of distribution.{0,50}prim',
    'gap':r'gaps? between (?:consecutive )?primes?|prime gaps?|hardy.{1,6}littlewood.{0,24}(?:prime|tuple)|prime.{1,7}tuples?|prime constellations?|de polignac|prime[- ]pairs?',
    'other':r'smooth numbers|rough numbers|friable integers|largest prime factor|least prime factor|smallest prime factor|prime divisors of shifted|squarefree values.{0,36}primes?',
}
RULES={k:re.compile(v,re.I) for k,v in TOPICS.items()}


def tags(text):
    value=' '.join((text or '').replace('$','').replace('\\','').replace('~',' ').split())
    return [key for key,p in RULES.items() if p.search(value)]


def harvest(folder,start,end,category='math:math:NT'):
    from scrapling.fetchers import Fetcher
    if date.fromisoformat(start)>date.fromisoformat(end):
        raise ValueError('Reversed time range')
    folder.mkdir(exist_ok=True,parents=True)
    args={'verb':'ListRecords','metadataPrefix':'arXivRaw','set':category,'from':start,'until':end}
    settings=folder/'query.json'
    if settings.exists() and json.loads(settings.read_text())!=args:
        raise ValueError('Use a fresh destination for different dates or categories')
    settings.write_text(json.dumps(args,indent=2)+'\n')
    logging.getLogger('scrapling').setLevel(logging.ERROR)
    seen=set()
    count=deleted=0
    records={}
    pages=[]
    latest=None
    last=time.monotonic()
    for page in range(1,1001):
        loc=folder/f'page-{page:04}.xml.gz'
        if loc.exists():
            raw=gzip.decompress(loc.read_bytes())
        else:
            for attempt in range(5):
                time.sleep(max(0,4.1+last-time.monotonic()))
                r=Fetcher.get(SERVICE,params=args,timeout=110,stealthy_headers=False,
                    retries=1,headers={'User-Agent':'TwinPrimeResearch/1.0 (public number theory metadata)'})
                last=time.monotonic()
                if r.status==200:
                    break
                delay=r.headers.get('retry-after','')
                if r.status in (429,503) and delay.isdigit() and int(delay)<=300:
                    time.sleep(max(5,int(delay)+1))
                elif r.status in (500,502,503,504):
                    time.sleep(min(60,10*2**attempt))
                else:
                    raise RuntimeError('arXiv HTTP '+str(r.status))
            else:
                raise RuntimeError('arXiv request unavailable')
            raw=r.body
        if b'<!DOCTYPE' in raw.upper():
            raise ValueError("XML declarations are not accepted")
        doc=ET.fromstring(raw)
        if not doc.tag.endswith('}OAI-PMH'):
            raise ValueError("Expected OAI-PMH")
        error=doc.find('{*}error')
        if error is not None and error.attrib.get('code')!='noRecordsMatch':
            raise RuntimeError('arXiv error '+str(error.attrib.get('code')))
        latest=doc.findtext('{*}responseDate')
        el=doc.findall('{*}ListRecords/{*}record')
        for record in el:
            head=record.find('{*}header')
            mark=head.findtext('{*}datestamp')
            if not start<=mark<=end:
                raise ValueError('Returned a record outside the requested dates')
            count+=1
            if head.get('status')=='deleted':
                deleted+=1
                continue
            entry=record.find('{*}metadata/{*}arXivRaw')
            if entry is None:
                raise ValueError("No arXivRaw")
            def get(name):
                return ' '.join(entry.findtext('{*}'+name,'').split())
            ident=get('id')
            if head.findtext('{*}identifier')!='oai:arXiv.org:'+ident or not re.fullmatch(r'[\w./-]+',ident):
                raise ValueError('Unknown identifier')
            versions=[dict(rev=x.attrib['version'],date=parsedate_to_datetime(
                x.findtext('{*}date')).date().isoformat()) for x in entry.findall('{*}version')]
            if not versions:
                raise ValueError('No version history at '+ident)
            row=dict(id=ident,versions=versions,title=get('title'),authors=get('authors'),
                     categories=get('categories'),doi=get('doi'),changed=mark,tags=tags(get('title')+' '+get('abstract')),
                     withdrawn=bool(re.search(r'withdrawn (by|due to)|paper has been withdrawn',
                                              get('comments')+' '+get('abstract'),re.I)))
            if ident in records and records[ident]!=row:
                raise ValueError('Inconsistent identity '+ident)
            records[ident]=row
        if not loc.exists():
            tmp=loc.with_suffix('.pending')
            tmp.write_bytes(gzip.compress(raw,mtime=0))
            tmp.replace(loc)
        pages.append(dict(rows=len(el),hash=hashlib.sha256(raw).hexdigest(),response=latest))
        token=doc.findtext('{*}ListRecords/{*}resumptionToken','').strip()
        print('Page',page,len(el),'rows,',len(records),'distinct, next page',bool(token),flush=True)
        if not token:
            break
        if token in seen:
            raise RuntimeError("Repeated token")
        seen.add(token)
        args={'verb':'ListRecords','resumptionToken':token}
    else:
        raise RuntimeError('Page guard hit')
    rows=list(records.values())
    report=dict(start=start,end=end,category=category,pages=pages,source=SERVICE,rows=count,
                deleted=deleted,unique=len(rows),repeat=count-deleted-len(rows),
                matched=sum(bool(x['tags']) for x in rows),
                tag_counts={k:sum(k in x['tags'] for x in rows) for k in RULES})
    (folder/'catalogue.jsonl').write_text(''.join(json.dumps(r,ensure_ascii=False)+'\n'
        for r in sorted(rows,key=lambda r:r['id'])))
    (folder/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report['unique'],'works,',report['matched'],'candidates')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    parser.add_argument('--from-date',default='2026-10-01')
    parser.add_argument('--until-date',default='2026-12-20')
    parser.add_argument('--set',default='math:math:NT')
    opt=parser.parse_args()
    harvest(opt.root,opt.from_date,opt.until_date,opt.set)
