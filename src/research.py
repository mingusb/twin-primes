#!/usr/bin/env python3
"""Reproduce the finite comparisons, separately from the proof replay.

Named data products have deterministic bytes. A changed paper input fails
--check, as does a missing generated proof. Runtime and cache hits are not
part of the reproducible result. There is no network service or LLM call.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess

from fact_data import ROOT, DEFAULT_CACHE, atomic_file

EVIDENCE = ROOT/'evidence'
NAMES = ('menu','collision','transfer','interval','shift','population','base','moments')


def progress(*parts):
    print(*parts, flush=True)


def compare_sources(src):
    for name, text in src.items():
        if (ROOT/(name+'.lean')).read_bytes() != text.encode():
            raise RuntimeError(f'{name}.lean differs from the generated proof input')


def aggregate_crosscheck(rows):
    """Compare both totals to the executable Lean functions, not only masks."""
    import sieve_mine
    cmd, env = sieve_mine.environment()
    content = ['import NeighborRun']
    for row in rows:
        content.append(f'#eval Near.measure {row["j"]} (ShiftTransfer.both {row["b"]})')
    with TemporaryDirectory() as tmp:
        script = Path(tmp)/'Aggregates.lean'
        script.write_text('\n'.join(content)+'\n')
        output = subprocess.run(cmd+['-j2','-DElab.async=false','-DwarningAsError=true',str(script)],
                   env=env, cwd=ROOT, text=True, capture_output=True)
    if output.returncode:
        raise RuntimeError((output.stderr+output.stdout)[-1200:])
    pairs = [tuple(map(int,x)) for x in re.findall(r'^\((\d+), (\d+)\)$', output.stdout, re.M)]
    if not pairs or pairs != [(r['step_two'],r['nearby']) for r in rows]:
        raise ArithmeticError(f'Array counts did not agree: {output.stdout[:300]}')
    for r in rows:
        r['aggregates_checked_against_lean'] = True


def run(steps, *, cache=DEFAULT_CACHE, smoke=False):
    if set(steps)-set(NAMES):
        raise ValueError('Unexpected experiment')
    if 'moments' in steps:
        import moments
        result = moments.study()
        compare_sources({'MomentExamples': moments.source(result)})
        yield 'moments', result
    if 'menu' in steps:
        import menu_search
        result = menu_search.study()
        compare_sources({'SearchWinners':menu_search.source(result)})
        yield 'menu', result
    if 'collision' in steps or 'transfer' in steps:
        import pressure
        import challenge_lean
        challenge = pressure.search()
        compare_sources(challenge_lean.modules(pressure.DEFAULT, challenge))
        if 'collision' in steps:
            yield 'collision', challenge
        if 'transfer' in steps:
            import transfer_study
            def report(x,hits):
                progress(' Window',x,'columns recovered from cache',hits[1])
            yield 'transfer', transfer_study.run(cache=cache, challenge=challenge, progress=report)
    if 'interval' in steps:
        import prefix_mine, sieve_mine
        last = 160 if smoke else 1_000_000
        methods = sieve_mine.load([prefix_mine.CAT])
        report, arrays = prefix_mine.scan(methods, 3, last, verify=range(3,min(last,1000)+1))
        _,truth,_,_ = arrays
        import numpy as np
        report['empty_windows'] = (np.flatnonzero(truth==0)+3).tolist()
        yield 'interval',report
    if 'shift' in steps:
        import nearby
        last = 16 if smoke else 26
        results = nearby.study(16,last,lean=tuple(range(16,min(last,18)+1)))
        aggregate_crosscheck(results[:4])
        yield 'shift',results
    if 'population' in steps:
        import population
        yield 'population',population.study(12,14 if smoke else 24)


    if 'base' in steps:
        import base_only
        yield 'base',base_only.study(12,14 if smoke else 24,13 if smoke else 17)


def encoding(data):
    return (json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2,
                       allow_nan=False)+'\n').encode()


def deliver(path, content, check):
    if check:
        if not path.is_file() or path.read_bytes() != content:
            raise RuntimeError('Changed result or missing reference: '+str(path))
    else:
        atomic_file(path,content)
    progress(path.name,sha256(content).hexdigest()[:16], 'matched' if check else 'saved')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    m = p.add_mutually_exclusive_group()
    m.add_argument('--check',action='store_true',help='Recompute and compare the published evidence')
    m.add_argument('--smoke',action='store_true',help='Reduced ranges for pipeline diagnostics')
    p.add_argument('--cache',type=Path,default=DEFAULT_CACHE)
    p.add_argument('--output',type=Path)
    p.add_argument('--stages',choices=NAMES,nargs='+')
    args = p.parse_args()
    steps = args.stages or NAMES
    if args.smoke and not args.stages:
        steps = [x for x in steps if x != 'transfer']
    base = args.output or (EVIDENCE if args.check else args.cache/('smoke' if args.smoke else 'new'))
    if args.smoke and base.resolve() == EVIDENCE:
        p.error('Reduced diagnostics cannot replace the full reference data.')
    done = set()
    for task,data in run(steps,cache=args.cache,smoke=args.smoke):
        deliver(base/(task+'.json'),encoding(data),args.check)
        done.add(task)
    if done!=set(steps):
        raise RuntimeError('Incomplete run')
    progress('Finished',len(done),'finite checks. Analytic hypotheses remain separate.')


if __name__ == '__main__':
    main()
