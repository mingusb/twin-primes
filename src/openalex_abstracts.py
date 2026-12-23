"""Read OpenAlex Works Parquet directly, without keeping abstracts.

A sub-process streams ordered metadata over a pipe. When a drive is owned by
another operating system, --interpreter and --library can point to that
system's Python and DuckDB. Only the parent writes result files. Compressed
shards are resumable and bound to the exact manifest and search specification.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time


def process_worker(folder, manifest_path, version, indices, thread_count, titles):
    import json
    from pathlib import Path
    import re
    import time
    import duckdb
    root=Path(folder)
    doc=json.loads((root/manifest_path).read_bytes())
    if doc['date']!=version:
        raise ValueError('Wrong snapshot')
    db=duckdb.connect(':memory:')
    db.execute("set enable_progress_bar=false")
    db.execute("set threads="+str(int(thread_count)))
    db.execute("set memory_limit='1300MB'")
    db.execute("set max_temp_directory_size='0B'")
    # Filter on exact substrings before expanding sparse token-position maps.
    # In particular, 'prime' also matches 'primes' and 'pseudoprimes'.
    needles=('prime','Prime','PRIME','Chowla','pseudoprim','Primzahl','jumeaux','gemelos','gemelli')
    qualifier=' OR '.join("contains(abstract_inverted_index,?)" for _ in needles)
    sql="""SELECT count(),count(abstract_inverted_index),
        list(struct_pack(id:=id,title:=title,doi:=doi,yr:=publication_year,
            withdrawn:=is_retracted,kind:=type,cited:=cited_by_count,
            r:=file_row_number,terms:=abstract_inverted_index))
        FILTER(WHERE ("""+qualifier+"""))
        ,count(title),list(struct_pack(id:=id,title:=title,doi:=doi,yr:=publication_year,
            withdrawn:=is_retracted,kind:=type,cited:=cited_by_count,
            r:=file_row_number)) FILTER(WHERE regexp_matches(title,?))
        FROM read_parquet(?, file_row_number=true)"""
    filters={
        'twins':r'\b(?:twin[ -]?prim(?:e|es)\b|prime[ -]?twins?\b|prime twin conjecture|primzahlzwilling|primos? g[eê]meos?|primos? gemelos?|premiers? jumeaux|primi gemelli)|孪生素|孪生质|雙生質|双子素',
        'gap2':r'\b(?:prime|primes|primality)\b.{0,78}\b(?:distance|differ(?:ence|ing)?(?: by)?|gap(?: of)?|apart)\s+(?:2|two)\b|(?:prime[- ]pairs?|constellations? of primes)\b|(?:p\s*\+\s*2\b|p\+2\b).{0,36}(?:prime|factor)',
        'sift':r'chen.{0,5}(?:theorem|sieve|prime|method)|(?:shifted|almost[- ]twin|almost twin|twin almost) primes?\b|(?:sieve|sieving) (?:parity|barrier)|parity (?:barrier|problem|phenomenon|obstruction)|prime[- ]producing sieve|(?:linear|selberg|dimension two|weighted) sieve',
        'fermat':r'pseudo[- ]?primes?\b|fermat (?:test|witness|probable prime)|carmichael numbers?\b|(?:fermat|strong).{0,15}(?:primality|probable prime)',
        'interval':r'(?:small |bounded |short |consecutive )?gaps? between (?:consecutive )?primes?|(?:small |short |bounded )?prime gaps?|admissible (?:k[- ]?)?tuples?|prime (?:k[- ]?)?tuples?|polignac.{0,6}conjecture|prime constellations?',
        'sign':r'\bchowla.{0,8}(?:conjecture|correlation)|(?:m[oö]bius|liouville).{0,58}(?:shifted|correlation|chowla)|(?:chowla|correlation).{0,58}(?:shifted primes|liouville|m[oö]bius)|m[oö]bius.{0,30}primes?.{0,24}progressions',
        'orders':r'(?:multiplicative order|order of (?:2|two)).{0,55}(?:modulo|prime)|(?:smooth|friable) (?:numbers|integers).{0,60}(?:sieve|modulo|primitive root|order|progression)',
    }
    rules={name:re.compile(expr,re.I) for name,expr in filters.items()}
    marker=re.compile(r'primes?\b|pseudoprim|primzahl|chowla|jumeaux|gemelos|gemelli')
    quick=re.compile('twin|jumeau|primzahl|gemel|g[eê]meo|孪生|雙生|双子|shifted|chen|siev|parity|pseud|fermat|carmichael|gap|distance|differ|pair|tuple|constellation|polignac|chowla|bius|liouville|order|smooth|friable|p\\+2',re.I)
    print(json.dumps({'worker':duckdb.__version__}),flush=True)
    for i in indices:
        tick=time.monotonic()
        item=doc['files'][i]
        if not item['url'].startswith('s3://openalex/data/parquet/works/') or '..' in item['url']:
            raise ValueError('Unknown source')
        name=root/item['url'].removeprefix('s3://openalex/')
        if name.stat().st_size!=item['meta']['content_length']:
            raise OSError('Wrong size at part '+str(i))
        rows,available,entries,n_titles,by_title=db.execute(sql,[*needles,titles,str(name)]).fetchone()
        indexed={}
        for entry in by_title or []:
            key=entry.pop('r')
            indexed[key]=dict(entry,row=key,title_hit=True)
        if rows!=item['meta']['record_count']:
            raise ValueError('Read count mismatch')
        hits=[]
        malformed=0
        for r in entries or []:
            raw=r.pop('terms')
            low=raw.lower()
            if not marker.search(low) or not quick.search(low):
                continue
            try:
                index=json.loads(raw)
                positions=[(p,t) for t,seq in index.items() for p in seq]
                words=' '.join(t for _,t in sorted(positions))
            except (AttributeError,TypeError,ValueError):
                malformed+=1
                continue
            topics=[k for k,v in rules.items() if v.search(words)]
            if topics:
                r['abstract_tags']=topics
                r['row']=r.pop('r')
                indexed.setdefault(r['row'],r)['abstract_tags']=topics
                hits.append(r['row'])
        package=dict(part=i,rows=rows,available=available,screened=len(entries or []),
                     null_title=rows-n_titles, title_hits=len(by_title or []), abstract_hits=len(hits),
                     malformed=malformed,hits=[indexed[k] for k in sorted(indexed)],seconds=round(time.monotonic()-tick,2))
        print(json.dumps(package,ensure_ascii=True,separators=(',',':')),flush=True)


def scan(manifest, folder, output, interpreter, library, threads, only=None):
    import inspect
    definition=inspect.getsource(process_worker)
    from openalex_scan import WIDE
    doc=json.loads(manifest.read_bytes())
    spec=dict(snapshot=doc['date'], title_pattern=WIDE, manifest=hashlib.sha256(manifest.read_bytes()).hexdigest(),
              implementation=hashlib.sha256(definition.encode()).hexdigest())
    output.mkdir(parents=True,exist_ok=True)
    signature=output/'run.json'
    if signature.exists() and spec!=json.loads(signature.read_bytes()):
        raise ValueError('Use a fresh output directory when inputs change')
    signature.write_text(json.dumps(spec,indent=2)+'\n')
    def part(i):
        return output/f'{i:04}.json.gz'
    wanted=list(range(len(doc['files']))) if only is None else list(only)
    missing=[i for i in wanted if not part(i).exists()]
    start=time.monotonic()
    if missing:
        args=(str(folder), 'data/parquet/works/manifest.json',doc['date'],missing,threads,WIDE)
        script=('import sys\n'+('sys.path.insert(0,'+ascii(library)+')\n' if library else '')+
            'exec('+ascii(definition)+')\nprocess_worker(*'+ascii(args)+')\n')
        with subprocess.Popen([interpreter,'-B','-u','-'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as child:
            child.stdin.write(script.encode('ascii'))
            child.stdin.close()
            info=child.stdout.readline()
            if not info:
                raise RuntimeError('Worker failed to start')
            print('DuckDB',json.loads(info)['worker'],'pending',len(missing),flush=True)
            for ordinal,i in enumerate(missing,1):
                line=child.stdout.readline()
                if not line:
                    raise RuntimeError('Worker stopped at '+str(i))
                packet=json.loads(line)
                if packet['part']!=i or packet['rows']!=doc['files'][i]['meta']['record_count']:
                    raise ValueError('Invalid return')
                staging=part(i).with_suffix('.pending')
                staging.write_bytes(gzip.compress(line.rstrip(),compresslevel=3,mtime=0))
                staging.replace(part(i))
                if ordinal<=3 or ordinal%20==0 or ordinal==len(missing):
                    print(ordinal,'of',len(missing),'part',i,packet['available'],
                        len(packet['hits']),packet['seconds'],round(time.monotonic()-start,1),flush=True)
            if child.wait()!=0:
                raise RuntimeError('Nonzero worker exit')
    summary=dict(spec,parts=len(wanted),rows=0,available=0,screened=0,malformed=0,hits=0,
                 title_hits=0,abstract_hits=0,null_title=0)
    for i in wanted:
        packet=json.loads(gzip.decompress(part(i).read_bytes()))
        if packet['part']!=i or packet['rows']!=doc['files'][i]['meta']['record_count']:
            raise ValueError('Mismatched cached shard')
        for field in ('rows','available','screened','malformed','title_hits','abstract_hits','null_title'):
            summary[field]+=packet[field]
        summary['hits']+=len(packet['hits'])
    if only is None:
        if summary['rows']!=doc['record_count']:
            raise ValueError('Missing works')
        (output/'complete.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('snapshot',help='Root of a dated OpenAlex snapshot on the host where the reader runs.')
    parser.add_argument('manifest',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--interpreter',default=sys.executable)
    parser.add_argument('--library')
    parser.add_argument('--threads',type=int,default=2)
    parser.add_argument('--parts',nargs='+',type=int)
    arg=parser.parse_args()
    scan(arg.manifest,arg.snapshot,arg.output,arg.interpreter,arg.library,arg.threads,arg.parts)
