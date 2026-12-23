"""Search the fixed fact table and transfer every tied rule without refitting it."""
from itertools import combinations
from pathlib import Path
import json
import numpy as np

from fact_data import ROOT, DEFAULT_CACHE, evaluate, load_panel, rule_versions
from fact_registry import registry


def mask(a):
    return int.from_bytes(np.packbits(a, bitorder="little"),"little")


def table(x,fs):
    rows,t,key,_=load_panel(x)
    y=np.frombuffer(t,dtype=np.uint8)
    pos,neg=mask(y==0),mask(y!=0)
    bits=[]
    versions=rule_versions()
    for f in fs:
        s,_=evaluate(f,rows,key,versions,DEFAULT_CACHE)
        col=np.frombuffer(s,dtype=np.uint8)
        bits.append(tuple(mask(col==v) for v in range(3)))
    return rows,pos,neg,bits


def search(pos,neg,bits):
    # Within each test, compress by the prime mask and its complement once.
    prime=[tuple(p & pos for p in col) for col in bits]
    comp=[tuple(p & neg for p in col) for col in bits]
    best=min(sum(c.bit_count() for p,c in zip(a,b) if p)
             for a,b in zip(prime,comp))
    pairs=[]
    for i,j in combinations(range(len(bits)),2):
        keys=[(k,l) for k in range(3) for l in range(3) if prime[i][k]&prime[j][l]]
        count=sum((comp[i][k]&comp[j][l]).bit_count() for k,l in keys)
        pairs.append((count,i,j,keys))
    low=min(item[0] for item in pairs)
    return best,len(pairs),[(i,j,k) for n,i,j,k in pairs if n==low],low


def transfer(choices,pos,neg,bits):
    out=[]
    for i,j,keys in choices:
        pred=0
        for k,l in keys:
            pred|=bits[i][k]&bits[j][l]
        out.append(((pred&neg).bit_count(),(pos&~pred).bit_count()))
    return out


def main():
    fs=registry((ROOT/"facts.toml").read_text())
    panels=[]
    for x in (10_000_000,20_000_000,40_000_000):
        rows,pos,neg,bits=table(x,fs)
        if not panels:
            single,N,choices,low=search(pos,neg,bits)
            print(len(fs),single,N,len(choices),low)
            print([(fs[i].name,fs[j].name,keys) for i,j,keys in choices[:6]])
        scores=transfer(choices,pos,neg,bits)
        fp,fn=zip(*scores)
        print(x,len(rows),pos.bit_count(),len(scores),sum(a+b==0 for a,b in scores),
              min(fp),max(fp),min(fn),max(fn),scores[0])
        panels.append(dict(X=x,rows=len(rows),primes=pos.bit_count(),scores=scores))
    payload=dict(tests=len(fs),best_single=single,pairs=N,best_pair=low,
                 rules=[(fs[i].name,fs[j].name,keys) for i,j,keys in choices],panels=panels)
    return payload

if __name__=="__main__":
    d=main()
    (DEFAULT_CACHE/"pair-mining.json").write_text(json.dumps(d,indent=2))
