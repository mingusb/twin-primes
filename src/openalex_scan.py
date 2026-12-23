"""Read-only OpenAlex Works scan. Retain citation metadata and row locators.
Source: the OpenAlex Works public Parquet snapshot, CC0. The local catalogue
is only for finding candidates. A title or abstract match is not evidence.
"""
from __future__ import annotations
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import time
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

# Broad lexical pass then filter separately. Preserve non-English leads.
WIDE = (r'(?i)primes?\b|pseudoprim|primzahl|jumeau|primos?\b|gemell[io]|'
        r'prostych|prostykh|просты[ех]|простых|близнец|双子|孪生|素数|質数|'
        r'goldbach|chowla|chen.s (theorem|sieve)|brun.s (theorem|sieve)|'
        r'(?:linear|larger|weighted|combinatorial|selberg|dimension|parity|upper.bound|lower.bound|chen|arithmetic) sieve|'
        r'sieve (?:of |method|bound|asymptotic|parity|coeffic|theor)|'
        r'carmichael (?:number|integ|function)|liouville (?:function|correlation)|'
        r'rough (?:number|integer)|smooth (?:number|integer)|friable|fermat (?:test|witnes)|'
        r'möbius (?:function|correlation)|moebius (?:function|correlation)|'
        r'bombieri.vinogradov|elliott.halberstam|chen primes|hardy.littlewood (?:k|conject)|'
        r'erd.s.kac|teräväinen|de.polignac|polymath8')
PREFIX = 's3://openalex/data/parquet/works/'


def scan_file(path,meta,index,root):
    if path.stat().st_size != meta['content_length']:
        raise OSError('Unexpected source size for '+str(path))
    f=pq.ParquetFile(path,pre_buffer=True)
    if f.metadata.num_rows!=meta['record_count']:
        raise ValueError(f'Unexpected number of rows at {index}')
    t=f.read(columns=['id','doi','title'],use_threads=True)
    if t.num_rows!=meta['record_count']:
        raise ValueError(f'Read failed at {index}')
    matched = pc.indices_nonzero(pc.match_substring_regex(t['title'],WIDE))
    kept=t.take(matched).to_pylist()
    for row,i in zip(kept,matched.to_pylist(),strict=True):
        row['part']=index
        row['row']=i
    result=dict(part=index,rows=t.num_rows,null=t['title'].null_count,
                hits=kept)
    target=root/f'{index:04}.json.gz'
    tmp=target.with_suffix('.pending')
    tmp.write_bytes(gzip.compress(json.dumps(result,ensure_ascii=False).encode(),compresslevel=3,mtime=0))
    tmp.replace(target)
    return (result['rows'],result['null'],len(kept))


def scan(info,archive,root):
    data=json.loads(info.read_bytes())
    root.mkdir(parents=True,exist_ok=True)
    version=root/'run.json'
    identifier=dict(manifest_sha256=sha256(info.read_bytes()).hexdigest(),
                    snapshot=data['date'],pattern=WIDE)
    if version.is_file() and json.loads(version.read_bytes())!=identifier:
        raise RuntimeError('Use a new output directory for changed inputs')
    if not version.is_file():
        version.write_text(json.dumps(identifier,indent=2)+'\n')
    pa.set_cpu_count(2)
    pa.set_io_thread_count(2)
    start=time.monotonic()
    rows=empty=hits=0
    parts=data['files']
    for n,i in enumerate(reversed(range(len(parts))),1):
        item=parts[i]
        if not item['url'].startswith(PREFIX) or '..' in item['url']:
            raise ValueError('Unexpected manifest key')
        path=archive/data['date']/item['url'].removeprefix('s3://openalex/')
        target=root/f'{i:04}.json.gz'
        if target.is_file():
            r=json.loads(gzip.decompress(target.read_bytes()))
            if r['part']!=i or r['rows']!=item['meta']['record_count']:
                raise ValueError('Unexpected cached data')
            a,b,c=r['rows'],r['null'],len(r['hits'])
        else:
            a,b,c=scan_file(path,item['meta'],i,root)
        rows+=a
        empty+=b
        hits+=c
        if n<=3 or n%20==0 or n==len(parts):
            print(n,len(parts),rows,empty,hits,round(time.monotonic()-start,1),flush=True)
    if rows!=data['record_count']:
        raise ValueError('Coverage failed')
    report=dict(rows=rows,null_title=empty,lexical_hits=hits,parts=len(parts),**identifier)
    (root/'complete.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('manifest',type=Path)
    p.add_argument('output',type=Path)
    opt=p.parse_args()
    scan(opt.manifest,opt.archive,opt.output)
