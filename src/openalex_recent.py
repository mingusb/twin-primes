"""Topic-specific companion to a quarterly OpenAlex Works snapshot.
The read-only queries below require no API key. Their date range is a
publication-date filter, not a backup of every change in the OpenAlex index.
"""
from __future__ import annotations
import argparse
from datetime import date,datetime,timezone
import hashlib
import json
from pathlib import Path
import time
import logging
import requests

URL='https://api.openalex.org/works'
FIELDS=('id,title,doi,publication_year,publication_date,language,type,is_retracted,'
        'authorships,referenced_works,cited_by_count,primary_location,ids')
QUERIES={
    'twins':'"twin prime" OR "twin primes" OR "prime twins" OR "nombres premiers jumeaux" OR "Primzahlzwillinge"',
    'sift':'"Chen primes" OR "Chen\'s theorem" OR "shifted primes" OR "almost twin primes" OR "sieve parity" OR "parity barrier" OR "linear sieve"',
    'test':'"Fermat pseudoprime" OR "simultaneous pseudoprime" OR "strong pseudoprimes" OR "Fermat test" OR "Carmichael numbers"',
    'near':'"gaps between primes" OR "prime gaps" OR "prime pairs" OR "prime tuples" OR "prime k-tuples"',
    'sign':'"Chowla conjecture" OR "Möbius function" OR "Liouville function" OR "Hardy-Littlewood-Chowla"',
    'orders':'"smooth numbers" OR "large prime factor" OR "order modulo primes" OR "multiplicative orders" OR "prime producing sieves"',
}


def fetch(session,params,mode='scrapling'):
    for wait in (1,2,4,8,16):
        try:
            if mode=='scrapling':
                from scrapling.fetchers import Fetcher
                logging.getLogger('scrapling').setLevel(logging.ERROR)
                r=Fetcher.get(URL,params=params,timeout=45,follow_redirects=False,
                    stealthy_headers=False,headers={'User-Agent':session.headers['User-Agent']},
                    retries=1)
                status,body=r.status,r.body
            else:
                r=session.get(URL,params=params,timeout=45,allow_redirects=False)
                status,body=r.status_code,r.content
        except (requests.ConnectionError,requests.Timeout):
            time.sleep(wait)
            continue
        if status==200:
            time.sleep(2)
            return json.loads(body)
        if status==429:
            message=str(json.loads(body).get('message','')) if body[:1]==b'{' else 'quota'
            retry=r.headers.get('retry-after','')
            if 'daily' in message.lower() or r.headers.get('x-ratelimit-remaining')=='0' or not retry.isnumeric() or int(retry)>60:
                raise RuntimeError(f'OpenAlex rate limit: {message[:125]}. Saved pages are reusable.')
            time.sleep(int(retry)+1)
            continue
        if status not in (500,502,503,504):
            raise RuntimeError(f'OpenAlex returned HTTP {status}')
        time.sleep(wait)
    raise RuntimeError('OpenAlex request failed')


def pull(directory,start,end,mode='scrapling'):
    if date.fromisoformat(start)>date.fromisoformat(end):
        raise ValueError('Dates out of order')
    directory.mkdir(exist_ok=True,parents=True)
    session=requests.Session()
    session.headers['User-Agent']='TwinPrimeResearch-LiteratureCheck/1.0'
    unique,receipts={},[]
    for name,q in QUERIES.items():
        query=f'from_publication_date:{start},to_publication_date:{end},title_and_abstract.search:{q}'
        signature=hashlib.sha256((query+FIELDS).encode()).hexdigest()[:12]
        seen,loaded,page=set(),0,1
        while True:
            params={'filter':query,'select':FIELDS,'sort':'publication_date:asc,ids.openalex:asc',
                    'page':page,'per_page':100}
            file=directory/f'{name}-{signature}-{page:03}.json'
            if file.is_file():
                resp=json.loads(file.read_bytes())
            else:
                if page>100:
                    raise RuntimeError('Partition this search by date')
                resp=fetch(session,params,mode)
                temp=file.with_suffix('.pending')
                temp.write_text(json.dumps(resp,ensure_ascii=False))
                temp.replace(file)
                time.sleep(.20)
            count=resp['meta']['count']
            results=resp['results']
            if not results and loaded<count:
                raise RuntimeError('Incomplete paging')
            for row in results:
                key=row['id']
                if not key.startswith('https://openalex.org/W') or not start<=row['publication_date']<=end:
                    raise ValueError('Unexpected ID or publication date')
                seen.add(key)
                unique[key]=row
            loaded+=len(results)
            if loaded>=count:
                break
            page+=1
        receipt=dict(group=name,filter=query,reported=count,rows=loaded,unique=len(seen),pages=page)
        receipts.append(receipt)
        print(name,count,loaded,len(seen),flush=True)
    summary=dict(source=URL,start=start,end=end,queries=receipts,unique=len(unique),
                 checked=datetime.now(timezone.utc).isoformat())
    (directory/'recent.jsonl').write_text(''.join(json.dumps(r,ensure_ascii=False)+'\n'
        for r in unique.values()))
    (directory/'index.json').write_text(json.dumps(summary,indent=2)+'\n')
    return summary


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path)
    p.add_argument('--start',default='2026-10-15')
    p.add_argument('--end',default='2026-12-20')
    p.add_argument('--client',choices=['requests','scrapling'],default='scrapling')
    opt=p.parse_args()
    print(pull(opt.root,opt.start,opt.end,opt.client)['unique'])
