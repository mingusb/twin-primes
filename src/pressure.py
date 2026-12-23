"""Fit nothing on challenge rows. Search, replay and report collisions.

The search deliberately selects rare failures. It measures whether exact
separation is possible, never the frequency of errors. Candidate primality
is provisional until independently checked by challenge_lean.py and Lean.
"""
from __future__ import annotations
import argparse
from dataclasses import asdict, dataclass
import json
from math import prod
from pathlib import Path
import tomllib
from typing import Callable, Iterable
import numpy as np
from sympy import isprime
import measurements
from fact_data import ROOT, atomic_file
from fact_registry import registry

DEFAULT = ROOT / 'research.toml'

@dataclass(frozen=True)
class Source:
    label: str
    family: str
    modulus: list[int]
    limit: int
    highest_base: int
    splitting: list[int]
    residues: list[int]

    def check(self):
        if not isinstance(self.label,str) or not self.label.isidentifier():
            raise ValueError("Expected a challenge identifier")
        if type(self.limit) is not int or self.limit < 1:
            raise ValueError("A positive search budget is required")
        if type(self.highest_base) is not int or self.highest_base < 2:
            raise ValueError("The largest base must be at least two")
        if not all(type(t) is list for t in (self.modulus,self.residues,self.splitting)):
            raise ValueError("Wheel settings must be lists")
        if not self.modulus or any(type(i) is not int or i < 2 for i in self.modulus):
            raise ValueError("Specify at least one positive wheel factor above one")
        if any(type(i) is not int or i < 3 or i%2==0 or not isprime(i)
               for i in self.residues+self.splitting):
            raise ValueError("Use odd primes for the wheel")

@dataclass(frozen=True)
class Pair:
    label: str
    q: int
    r: int
    offset: int
    @property
    def n(self):
        return self.q*self.r
    @property
    def anchor(self):
        return self.n+self.offset

def config(filename=DEFAULT):
    path = Path(filename)
    doc = tomllib.loads(path.read_text())
    if set(doc) != {'version','fact_files','windows','anchor_search','challenge'} or doc['version'] != 1:
        raise ValueError("Unknown experiment format or version")
    windows = doc["windows"]
    if (len(windows)<2 or any(type(x) is not int or x<3 for x in windows)
            or any(2*x > y for x,y in zip(windows, windows[1:]))):
        raise ValueError("Provide disjoint, increasing fitting and transfer windows")
    if type(doc['anchor_search']) is not int or doc['anchor_search'] < 6:
        raise ValueError("No room for a twin-prime anchor")
    files = [path.parent / p for p in doc['fact_files']]
    chunks, offsets = [], []
    for f in files:
        chunks.append(f.read_text())
        facts = registry('\n'.join(chunks))
        offsets.append(len(facts))
    if not offsets or offsets[0] < 2 or any(x>=y for x,y in zip(offsets, offsets[1:])):
        raise ValueError("The fact files must contribute new measurements")
    src = [Source(**c) for c in doc['challenge']]
    if not src or len({s.label for s in src})!=len(src):
        raise ValueError("Expected unique challenge labels")
    for s in src:
        s.check()
    return doc, facts, offsets, src

def linked(source, first):
    """Sample a progression. The small-prime filters only guide this search."""
    m = prod(source.modulus)
    k0 = (max(first,2**50)+m-1)//m
    wheel = sorted(set(source.splitting+source.residues))
    filters = {}
    for p in wheel:
        def allowed(k):
            q,r = m*k+1, 2*m*k+1
            return (pow(r,(p-1)//2,p)==1 and q%p!=0 and (q*r-2)%p!=0 and
                    (p not in source.splitting or pow(q,(p-1)//2,p)==1))
        filters[p] = np.array([allowed(i) for i in range(p)], dtype=np.bool_)
    # Only the progression index uses NumPy. All candidate arithmetic is exact Python int.
    for start in range(k0,k0+source.limit,262144):
        end = min(k0+source.limit,start+262144)
        if not filters:
            indices = range(start,end)
        else:
            v = np.arange(end-start,dtype=np.int64)
            for p,mask in filters.items():
                v = v[mask[(v+start%p)%p]]
            indices = (start+i for i in v.tolist())
        for k in indices:
            d = m*k
            q,r = d+1,2*d+1
            if not isprime(q) or not isprime(r):
                continue
            # Cheap necessary tests before the full row comparison.
            if source.highest_base >= 13 and any(pow(a,d//2,r)!=1 for a in (2,3,5,7,11,13)):
                continue
            n = q*r
            row = measurements.Observation(n,True)
            if not all(measurements.test_strong(row,0,a) for a in (2,3)):
                continue
            if isprime(n-2):
                yield q,r

SourceFunction = Callable[[Source,int],Iterable[tuple[int,int]]]
SOURCES: dict[str,SourceFunction] = {'linked': linked}

def encode(n,facts):
    """Only for rows whose strict status has been independently established."""
    row = measurements.Observation(n,True)
    result = []
    for f in facts:
        answer = getattr(measurements,'test_'+f.test)(row,*f.args)
        if answer is not None and type(answer) is not bool:
            raise ValueError('Invalid reading from '+f.name)
        result.append(0 if answer is None else (1 if answer else 2))
    return bytes(result)

def anchor(n,budget):
    for step in range(6,budget+1,6):
        if isprime(n+step-2) and isprime(n+step):
            return step
    return None

def eligible(pair,window):
    q,r = pair.q,pair.r
    return (1<q<r and pair.offset>0 and all(isprime(a) for a in
            (q,r,pair.n-2,pair.anchor-2,pair.anchor)) and
            window < pair.n-2 < pair.anchor-2 <= 2*window and 2*window+2<q**5
            and q**200>=pair.n**99)

def discover(facts, sources, budget, plugins=None):
    providers = dict(SOURCES)
    if plugins:
        providers.update(plugins)
    cases,window = [],None
    for spec in sources:
        if spec.family not in providers:
            raise ValueError("No such challenge provider: "+spec.family)
        chosen = [f for f in facts if f.test!='fermat' or f.args[0]<=spec.highest_base]
        first = 2**50 if not cases else cases[-1].q
        for q,r in providers[spec.family](spec,first):
            if not (type(q) is type(r) is int and 1<q<r and isprime(q) and isprime(r)):
                raise ValueError("Provider must propose ordered prime factors")
            n = q*r
            if q**200<n**99 or not isprime(n-2):
                continue
            step = anchor(n,budget)
            if step is None:
                continue
            case = Pair(spec.label,q,r,step)
            test_window = window or n-3
            if not eligible(case,test_window):
                continue
            if encode(n,chosen)!=encode(n+step,chosen):
                continue
            cases.append(case)
            window = test_window
            break
        else:
            raise LookupError(f'No matching rows in the requested search for {spec.label}')
    return window,cases

def report(facts,offsets,window,cases):
    out=[]
    for pair in cases:
        if not eligible(pair,window):
            raise ValueError('Unverified challenge conditions')
        u,v = encode(pair.n,facts),encode(pair.anchor,facts)
        diff=[f.name for f,x,y in zip(facts,u,v,strict=True) if x!=y]
        out.append({**asdict(pair),'composite':pair.n,'start':pair.n-2,
            'twin_start':pair.anchor-2,'prime_partner':pair.anchor,
            'equal_prefixes':[k for k in offsets if u[:k]==v[:k]],
            'differences':diff,'readings':u.hex(),'control':v.hex(),
            'counts':dict(yes=u.count(1),no=u.count(2),abstain=u.count(0))})
    return {'X':window,'table_sizes':offsets,'cases':out}

def search(filename=DEFAULT):
    doc,facts,offsets,sources=config(filename)
    w,rows=discover(facts,sources,doc['anchor_search'])
    return report(facts,offsets,w,rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config',type=Path,default=DEFAULT)
    parser.add_argument('--out',type=Path,default=ROOT/'.fact-cache/challenge.json')
    args=parser.parse_args()
    result=search(args.config)
    atomic_file(args.out,(json.dumps(result,indent=2)+'\n').encode())
    for r in result['cases']:
        print(r['label'],r['equal_prefixes'],r['differences'])
