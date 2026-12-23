"""Exact empirical prime/composite overlap for large fact lists.

After a label-pure split, every refinement stays pure. Skip that bucket
forever. This computes overlap only. It does not generate predictions.
"""
import argparse
from collections import defaultdict
from pathlib import Path
from time import perf_counter

from fact_data import ROOT,load_panel
from fact_registry import registry
from prime_sources import csv_file
import measurements


def split(rows,truth,facts):
    if len(rows)!=len(truth):
        raise ValueError("inconsistent lengths")
    pos=truth.count(0)
    neg=len(rows)-pos
    active=[range(len(rows))] if pos and neg else []
    last=pos*neg
    yield ("fact","evaluated_rows","ambiguous_rows","best_errors","weighted_overlap",
           "overlap_removed","tv_numerator","tv_denominator")
    for f in facts:
        more=[]
        reads=mass=mixed=err=0
        rule=getattr(measurements,"test_"+f.test)
        for indices in active:
            parts=defaultdict(list)
            for i in indices:
                z=rule(rows[i],*f.args)
                if z is not None and type(z) is not bool:
                    raise ValueError(f.name)
                parts[z].append(i)
            reads+=len(indices)
            for part in parts.values():
                a=sum(truth[i]==0 for i in part)
                b=len(part)-a
                if a and b:
                    more.append(part)
                    mixed+=a+b
                    mass+=min(a*neg,b*pos)
                    err+=min(a,b)
        if mass>last:
            raise ArithmeticError("overlap increased")
        yield (f.name,reads,mixed,err,mass,last-mass,pos*neg-mass if pos and neg else "",pos*neg)
        active=more
        last=mass


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--registry",type=Path,default=ROOT/"prime_bank.toml")
    ap.add_argument("--x",type=int,default=20000000)
    ap.add_argument("--out",type=Path)
    opt=ap.parse_args()
    start=perf_counter()
    fs=registry(opt.registry.read_text())
    data,t,*_=load_panel(opt.x)
    audit=list(split(data,t,fs))
    csv_file(opt.out or ROOT/"corpus_results"/f"split-{opt.x}.csv",audit)
    evaluated=sum(r[1] for r in audit[1:])
    print(f"{len(fs):,} entries. {evaluated:,} of {len(fs)*len(t):,} row evaluations required.")
    print(f"Best binary errors {audit[-1][3]:,}. Elapsed {perf_counter()-start:.2f}s.")
