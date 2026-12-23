"""Produce a reproducible discovery index without republishing abstracts.

An entry is a lead. The source ledger and the bibliography record which
statements were read and what can actually use them. A tag, DOI, citation
count, paper title or release date never discharges a Lean hypothesis.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass,field
import gzip
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from arxiv_intake import tags

TRANS={'fermat':'ferm','interval':'gap','gap2':'gap','sift':'sieve','orders':'orders',
       'near':'gap','test':'ferm'}
TWINS=re.compile(r'twin[- ]?prime|prime[- ]?twin|primzahlzwilling|primos? g[eê]meos?|'
                 r'primos? gemelos?|premiers? jumeaux|primi gemelli|孪生素|孪生质|'
                 r'雙生質|双子素|просты[ех].{0,15}близнец|близнец.{0,15}просты[ех]',re.I)
OFF=re.compile(r'prim(?:e|ing) edit|genome edit|crispr|guide RNA|genomic|plasmid|'
               r'twin[- ]prime elliptic curve|difference sets?|hadamard|'
               r'galvanic|polymerase|neural network sieve',re.I)
MORE=re.compile(r'prime.{0,15}progressions?|gallagher.{0,7}larger sieve|'
                r'bombieri.vinogradov|selberg.{0,7}sieve|brun.{0,6}sieve|'
                r'primes? in (very )?short intervals|(?:probable|pseu[d]?o)[ -]?primes?',re.I)
TEST=re.compile(r'carmichael (?:numbers?|integers?)|pseudoprim|probable primes?|fermat test',re.I)
ID=re.compile(r'(?:arxiv[.:/ ]+|[./]abs/)?([0-9]{4}\.[0-9]{4,5})(?:v\d+)?$',re.I)
PRE='https://openalex.org/W'


def line(s):
    return ' '.join(unicodedata.normalize('NFKC',str(s or '')).split())


def doi(s):
    return re.sub(r'^(?:https?://(?:dx\.)?doi.org/|doi:\s*)','',line(s).casefold())


def wa(s):
    w=line(s).removeprefix(PRE).removeprefix('W')
    if not w.isdecimal():
        raise ValueError('Unexpected OpenAlex identifier')
    return 'W'+w


def ax(s):
    d=doi(s)
    if d.startswith('10.48550/arxiv.'):
        return d.removeprefix('10.48550/arxiv.').split('v')[0]
    return ''


def classify(title,other):
    groups={TRANS.get(k,k) for k in other}
    groups.update(tags(title))
    if TWINS.search(title):groups.add('twins')
    if TEST.search(title):groups.add('ferm')
    if MORE.search(title):groups.add('method')
    if not groups:return [],'wide only'
    # Preserve rather than delete the off-topic and withdrawn leads.
    if OFF.search(title):band='off topic'
    elif 'twins' in groups:band='twin-prime term'
    elif groups & {'shifted','ferm','sieve','sign','orders'}:band='test or estimate'
    else:band='background'
    return sorted(groups),band


def readjson(f):
    return json.loads(f.read_bytes())


def stream(f):
    with f.open(encoding='utf-8') as data:
        for x in data:
            yield json.loads(x)


@dataclass
class Row:
    identifiers:set[str]=field(default_factory=set)
    sources:set[str]=field(default_factory=set)
    source_tags:set[str]=field(default_factory=set)
    dois:set[str]=field(default_factory=set)
    arxiv:set[str]=field(default_factory=set)
    title:str=''
    year:int|None=None
    cited:int|None=None
    retracted:bool=False
    updated:str=''
    version:str=''
    published:str=''
    def record(self,key):
        ts,band=classify(self.title,self.source_tags)
        return dict(key=key,title=self.title,year=self.year,openalex=sorted(self.identifiers),
          arxiv=sorted(self.arxiv),doi=sorted(self.dois),tags=ts,source=sorted(self.sources),
          flags=sorted(self.source_tags),status='withdrawn or retracted' if self.retracted else band,
          citation_count_at_capture=self.cited,latest_revision=self.version,arxiv_update=self.updated,
          first_submission=self.published)


class Intake:
    def __init__(self):
        self.rows={}
        self.parent={}
    def key(self,x):
        self.parent.setdefault(x,x)
        while x!=self.parent[x]:
            self.parent[x]=self.parent[self.parent[x]]
            x=self.parent[x]
        return x
    def add(self,s,source,topics,arxiv=False):
        identities=set()
        doiSet={v for v in (doi(q) for q in (s.get('doi') or '').split()) if
                re.fullmatch(r'10\.[0-9]{4,9}/[^\s]+',v)}
        if arxiv:
            identifiers={s['id']}
        else:
            identities.add(wa(s['id']))
            identifiers={ax(d) for d in doiSet if ax(d)}
        links=sorted(identities|{'arxiv:'+x for x in identifiers}|{'doi:'+x for x in doiSet})
        key=min(self.key(x) for x in links)
        dst=self.rows.setdefault(key,Row())
        for k in sorted({self.key(x) for x in links}-{key}):
            self.parent[k]=key
            if k not in self.rows:continue
            old=self.rows.pop(k)
            for name in ('identifiers','sources','source_tags','dois','arxiv'):
                getattr(dst,name).update(getattr(old,name))
            dst.retracted|=old.retracted
            for fld in ('title','year','cited','updated','version','published'):
                if not getattr(dst,fld):setattr(dst,fld,getattr(old,fld))
        dst.identifiers.update(identities)
        dst.arxiv.update(identifiers)
        dst.sources.add(source)
        dst.dois.update(doiSet)
        dst.source_tags.update(topics)
        if s.get('title') and (not dst.title or arxiv):dst.title=line(s['title'])
        if arxiv:
            dst.version=s['versions'][-1]['rev']
            dst.published=s['versions'][0]['date']
            dst.updated=s['changed']
            dst.year=dst.year or int(dst.published[:4])
        else:
            dst.year=s.get('yr') or s.get('publication_year') or dst.year
            new=s.get('cited',s.get('cited_by_count'))
            if new is not None:dst.cited=int(new)
        dst.retracted |= bool(s.get('withdrawn') or s.get('is_retracted'))


def check_title_coverage(work,packet):
    path=work/'titles'/f"{packet['part']:04}.json.gz"
    if not path.is_file():return 0
    control=json.loads(gzip.decompress(path.read_bytes()))
    def subset(rows):
        return sorted((h['row'],h['id'],h['title'],h.get('doi')) for h in rows)
    by_title=[x for x in packet['hits'] if x.get('title_hit')]
    if (packet['rows']!=control['rows'] or packet['null_title']!=control['null'] or
            subset(control['hits'])!=subset(by_title)):
        raise ValueError(f'Title scans disagree on part {packet["part"]}')
    return packet['rows']


def collect(work,partial=False):
    intake=Intake()
    info=readjson(work/'manifest.json')
    shards=work/'abstracts'
    runspec=readjson(shards/'run.json')
    if runspec['manifest']!=hashlib.sha256((work/'manifest.json').read_bytes()).hexdigest():
        raise ValueError('Stale manifest')
    counts=Counter()
    for file in sorted(shards.glob('*.json.gz')):
        pkt=json.loads(gzip.decompress(file.read_bytes()))
        i=pkt['part']
        if file.name!=f'{i:04}.json.gz' or pkt['rows']!=info['files'][i]['meta']['record_count']:
            raise ValueError('Wrong part')
        for f in ('rows','null_title','available','malformed','screened','title_hits','abstract_hits'):
            counts[f]+=pkt[f]
        counts['shards']+=1
        counts['crosschecked_rows']+=check_title_coverage(work,pkt)
        counts['lexical_union']+=len(pkt['hits'])
        for s in pkt['hits']:
            counts['only_abstract']+=int(not s.get('title_hit'))
            intake.add(s,'snapshot',s.get('abstract_tags',[]))
    if not partial and (not (shards/'complete.json').is_file() or counts['rows']!=info['record_count']
            or counts['shards']!=len(info['files'])):
        raise ValueError('Snapshot incomplete. Use --partial for a provisional file.')
    overview=dict(provisional=partial,snapshot=info['date'],bulk=dict(counts))
    if (work/'november.json').is_file():
        nov=readjson(work/'november.json')
        for s in nov['hits']:intake.add(s,'local supplement',[])
        overview['supplement']=dict(total=nov['total'],titles=nov['with_title'],lexical_hits=len(nov['hits']))
    latest=work/'recent'
    if (latest/'index.json').exists():
        doc=readjson(latest/'index.json')
        seen=set()
        for r in doc['queries']:
            group=r['group']
            pages=list(latest.glob(group+'-*-*.json'))
            from openalex_recent import FIELDS
            sig=hashlib.sha256((r['filter']+FIELDS).encode()).hexdigest()[:12]
            local=set()
            for index in range(1,r['pages']+1):
                part=readjson(latest/f"{group}-{sig}-{index:03}.json")
                for s in part['results']:
                    seen.add(s['id'])
                    local.add(s['id'])
                    intake.add(s,'live OpenAlex',[group])
            if len(local)!=r['unique']:raise ValueError('Unexpected size')
        if len(seen)!=doc['unique']:raise ValueError('Identity mismatch')
        overview['live']=dict(start=doc['start'],end=doc['end'],checked=doc['checked'],
                              matches={q['group']:q['unique'] for q in doc['queries']},unique=len(seen))
    papers,sets={},{}
    for f in sorted(work.glob('arxiv*/catalogue.jsonl')):
        query=readjson(f.parent/'summary.json')
        sets[query['category']]=dict(unique=query['unique'],matched=query['matched'],
                                    start=query['start'],until=query['end'])
        for r in stream(f):
            papers[r['id']]=r
            if r['tags']:intake.add(r,'arXiv',r['tags'],True)
    records=[x.record(k) for k,x in sorted(intake.rows.items())]
    ar_hits=[r for r in papers.values() if r['tags']]
    overview['arxiv']=dict(unique=len(papers),flags=len(ar_hits),sets=sets,
      latest_change=max((r['changed'] for r in papers.values()),default=None),
      tag_counts=dict(Counter(t for r in ar_hits for t in r['tags'])),
      matched_in_live_openalex=sum(len(x['arxiv']) for x in records if
              'arXiv' in x['source'] and 'live OpenAlex' in x['source']),
      matched_in_bulk_openalex=sum(len(x['arxiv']) for x in records if
              'arXiv' in x['source'] and 'snapshot' in x['source']))
    overview['deduplication']='OpenAlex ID, exact normalized DOI, arXiv ID. A preprint and journal version may remain distinct.'
    overview['merge']=dict(total=len(records),by_group=dict(Counter(x['status'] for x in records)))
    return records,overview


def write_catalogue(work,dest,partial=False):
    rows,summary=collect(work,partial)
    chosen=[x for x in rows if x['tags']]
    def score(row):
        return (row['status'] in {'withdrawn or retracted','off topic'},'twins' not in row['tags'],
                -len(row['tags']),-(row['year'] or 0),-(row['citation_count_at_capture'] or 0),row['key'])
    chosen.sort(key=score)
    dest.mkdir(exist_ok=True,parents=True)
    for name,users in [('leads',chosen),('revisions',[r for r in chosen if 'arXiv' in r['source']])]:
        (dest/(name+'.jsonl')).write_text(''.join(json.dumps(row,ensure_ascii=False,sort_keys=True)+'\n'
            for row in users),encoding='utf-8')
    (dest/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
    print(summary['bulk'])
    print(summary['arxiv']['unique'],summary['arxiv']['flags'],summary['merge'])


if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('input',type=Path)
    arg.add_argument('output',type=Path)
    arg.add_argument('--partial',action='store_true')
    conf=arg.parse_args()
    write_catalogue(conf.input,conf.output,conf.partial)
