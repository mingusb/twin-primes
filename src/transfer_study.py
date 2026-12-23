"""Fit once on the first window, freeze the lookup rules, then score.

A rule records the exact answer strings observed on primes in the fitting
window. Transfer windows and constructed collisions never affect that set.
The number of spurious positives or misses is an observation, not a proof.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from typing import Iterable

import numpy as np
from fact_data import DEFAULT_CACHE, atomic_file, load_panel, evaluate, rule_versions
from mine_pairs import mask
from pressure import DEFAULT, config

@dataclass(frozen=True)
class Rule:
    i: int
    j: int
    allowed: tuple[tuple[int,int], ...]

    def score(self, table, pos, neg):
        accept = 0
        for a,b in self.allowed:
            accept |= table[self.i][a] & table[self.j][b]
        return ((neg & accept).bit_count(), (pos & ~accept).bit_count())

    def accepts(self, answers):
        return (answers[self.i], answers[self.j]) in self.allowed

    def description(self, facts):
        return [facts[self.i].name, facts[self.j].name, self.allowed]

def learn(table, pos, indices: Iterable[tuple[int,int]]):
    if not pos:
        raise ValueError('Need at least one training prime')
    prime = [tuple(m & pos for m in a) for a in table]
    return [Rule(i,j,tuple((u,v) for u,x in enumerate(prime[i])
                         for v,y in enumerate(prime[j]) if x & y))
            for i,j in indices]

def panel(x, facts, versions, cache):
    rows, truth, key, hit = load_panel(x, cache)
    labels = np.frombuffer(truth,dtype=np.uint8)
    pos, neg = mask(labels==0),mask(labels!=0)
    if not neg or not pos:
        raise ValueError(f'Expected both classes in the window at {x}')
    table, hits = [], 0
    hasher = sha256()
    for j,f in enumerate(facts):
        data,cached = evaluate(f,rows,key,versions,cache)
        hits += cached
        a = np.frombuffer(data,dtype=np.uint8)
        table.append(tuple(mask(a==v) for v in range(3)))
        hasher.update(data)
    meta = dict(X=x,rows=len(rows),primes=pos.bit_count(),composite=neg.bit_count(),
                labels_sha256=sha256(truth).hexdigest(),columns_sha256=hasher.hexdigest())
    return table,pos,neg,meta,(hit,hits)

def run(file=DEFAULT, cache=DEFAULT_CACHE, challenge=None, *, progress=None):
    doc,facts,stages,_ = config(file)
    if any(b <= a for a,b in zip([0]+stages,stages)):
        raise ValueError('Each stage must add at least one measurement')
    versions = rule_versions()
    windows, cuts, active, singles, curve = [],[],None,None,[]
    for x in doc['windows']:
        table,pos,neg,meta,usage = panel(x,facts,versions,cache)
        windows.append(meta)
        if progress:
            progress(x,usage)
        if active is None:
            indices = sorted(combinations(range(len(facts)),2),key=lambda ij:ij[::-1])
            active = learn(table,pos,indices)
            singles = learn(table,pos,((i,i) for i in range(len(facts))))
            frozen = sha256(json.dumps([r.description(facts) for r in active],
                             separators=(',',':')).encode()).hexdigest()
        # A rule is permanently marked imperfect at its first mistake.
        sc = [s.score(table,pos,neg) for s in singles]
        if not cuts:
            single_totals = [(0,0)] * len(sc)
        single_totals = [(fp+u,fn+v) for (fp,fn),(u,v) in zip(single_totals,sc,strict=True)]
        keep = []
        for rule in active:
            fp,fn = rule.score(table,pos,neg)
            if fp+fn==0:
                keep.append(rule)
        active = keep
        cuts.append([sum(r.j < limit for r in active) for limit in stages])
        curve.append(dict(X=x, error_free_through_window=cuts[-1]))
    result = []
    for j,(lo,hi) in enumerate(zip([0]+stages[:-1],stages,strict=True)):
        old, new = [r for r in active if r.j<lo],[r for r in active if lo<=r.j<hi]
        joint = [r for r in new if sum(single_totals[r.i]) and sum(single_totals[r.j])]
        n = hi*(hi-1)//2
        record = dict(columns=hi,pairs=n,added_pairs=n-lo*(lo-1)//2,
            perfect_training=cuts[0][j],perfect_all=len(old)+len(new),
            new_perfect=len(new),new_while_both_err_alone=len(joint))
        if hi-lo==1:
            record.update(added_test=facts[lo].name,
                          single_errors_fp_fn=list(single_totals[lo]),
                          complementary=[dict(test=facts[r.i].name,
                            single_errors_fp_fn=list(single_totals[r.i])) for r in joint])
        result.append(record)
    checks=[]
    if challenge is not None:
        if challenge['table_sizes'] != stages:
            raise ValueError('Challenge uses a different catalog')
        for case in challenge['cases']:
            u,v = bytes.fromhex(case['readings']),bytes.fromhex(case['control'])
            if len(u)!=len(facts) or len(v)!=len(facts) or max(u+v)>2:
                raise ValueError('Invalid challenge profile')
            for k in stages:
                selection=[r for r in active if r.j<k]
                wrong=sum(r.accepts(u) or not r.accepts(v) for r in selection)
                if u[:k]==v[:k] and wrong!=len(selection):
                    raise AssertionError('Contradictory answers on identical profiles')
                checks.append(dict(case=case['label'],columns=k,
                    broken_perfect_rules=wrong,perfect_rules=len(selection)))
    return dict(fit_X=doc['windows'][0],windows=windows,stages=result,transfer=curve,
        frozen_rules_sha256=frozen,challenges=checks)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--config',type=Path,default=DEFAULT)
    p.add_argument('--cache',type=Path,default=DEFAULT_CACHE)
    p.add_argument('--challenge',type=Path)
    p.add_argument('--out',type=Path,default=DEFAULT_CACHE/'transfer.json')
    a=p.parse_args()
    report=run(a.config,a.cache,json.loads(a.challenge.read_text()) if a.challenge else None,
        progress=lambda x,u: print(f'X={x} reused {u[1]} columns',flush=True))
    atomic_file(a.out,(json.dumps(report,indent=2)+'\n').encode())
    for s in report['stages']:
        print(s['columns'],s['pairs'],s['perfect_training'],s['perfect_all'],
              s['new_perfect'],s['new_while_both_err_alone'])
