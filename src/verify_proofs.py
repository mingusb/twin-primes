#!/usr/bin/env python3
"""Fresh build and two replays of the same sources. No cached project oleans.

Run under lake env with Lean 4.36 and LEAN4LEAN set to a compatible checker.
The manifest is written atomically, and only if every module passes. A missed
replay or a wrong tool version is a failure. The optional --compile-only mode
writes a separate log and cannot certify a two-checker replay.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = 'PaperLib.NumberTheory.Prime.GoldbachTwin'
EXTERNAL = '2bfeca9bd2dfdb0564e5883ceb2df325444ef72620df088418810450a6123768'
LEAN_REV = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SAFE_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice', 'choice'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inputs():
    sources = {p.stem: p for p in sorted(ROOT.glob('*.lean'))}
    sources[PAPER] = ROOT / (PAPER.replace('.', '/') + '.lean')
    if sha(sources[PAPER]) != EXTERNAL:
        raise ValueError('Changed external statement. Review the intended specification.')
    for name, path in sources.items():
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', name) or path.is_symlink():
            raise ValueError(f'Unexpected source {name}')
    return sources

def ordered(sources):
    order, active = [], set()
    def visit(m):
        if m in order:
            return
        if m in active:
            raise ValueError(f'Circular import involving {m}')
        active.add(m)
        for dep in re.findall(r'^(?:public\s+)?import\s+(\S+)', sources[m].read_text(), re.M):
            if dep in sources:
                visit(dep)
            elif not dep.startswith(('Mathlib.', 'Lean.', 'Std.')) and dep not in ('Lean', 'Std'):
                raise ValueError(f'{m} has untracked import {dep}')
        active.remove(m)
        order.append(m)
    visit(PAPER)
    for name in sources:
        visit(name)
    return order

def manifest(sources):
    return {str(p.relative_to(ROOT)): sha(p) for p in sources.values()}

def check_sources(sources, path):
    matches = re.findall(r'^([a-f0-9]{64})  (.+\.lean)$', path.read_text(), re.M)
    expected = {p: h for h, p in matches}
    actual = manifest(sources)
    if expected != actual or len(matches) != len(expected):
        diff = sorted(p for p in actual.keys() | expected.keys() if actual.get(p) != expected.get(p))
        raise ValueError(f'Source set or hashes changed, or duplicate entries in {path}. Files: {diff}')

AUDIT = """open Lean Elab Command
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for m in modules do
    let some i := env.getModuleIdx? m.toName | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty audit for {m}"
    for n in names do
      let some ci := env.find? n | throwError "Unknown declaration {n}"
      let used ← collectAxioms n
      for a in used do
        unless allowed.contains a do
          throwError "Unexpected axiom {a} in {n}"
      if ci.isTheorem then proofs := proofs + 1
      total := total + 1
  logInfo m!"AXIOMS {modules.length} modules {total} declarations {proofs} theorems"
"""

def audit_source(order):
    if not order or len(set(order)) != len(order):
        raise ValueError('Empty or duplicate module inventory')
    return ('\n'.join('import ' + m for m in order)
            + '\ndef modules := ' + json.dumps(order) + '\n' + AUDIT + '\n')

def run(args):
    src = inputs()
    order = ordered(src)
    if not args.new_snapshot:
        check_sources(src, ROOT / 'replay.log')
    if args.check_only:
        print(f'Checked {len(order)} source files.')
        return
    info = subprocess.check_output(['lean', '--version'], text=True).strip()
    if '4.36.0,' not in info or LEAN_REV not in info:
        raise ValueError(f'Expected Lean 4.36.0, found {info}')
    checkers = {} if args.compile_only else {
        'leanchecker': shutil.which('leanchecker'),
        'lean4lean': shutil.which(os.environ.get('LEAN4LEAN', 'lean4lean'))}
    for name, path in checkers.items():
        if not path:
            raise FileNotFoundError(f'{name} is required. See the toolchain instructions.')
    out = Path(args.output or ('compile.log' if args.compile_only else 'verified.log')).resolve()
    if args.compile_only and out.name == 'replay.log':
        raise ValueError('A compile-only log cannot replace the replay manifest')
    before = manifest(src)
    with tempfile.TemporaryDirectory(prefix='twin-replay-') as work_name:
        work = Path(work_name)
        for p in src.values():
            dest = work / p.relative_to(ROOT)
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(p, dest)
            if sha(dest) != before[str(p.relative_to(ROOT))]:
                raise RuntimeError(f'Changed during copy: {p}')
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join([str(work), *(
            str(Path(x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep)
            if x and Path(x).resolve() != ROOT)])
        def command(argv, label):
            proc = subprocess.run(argv, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if proc.returncode or re.search(r'(?im)found a problem|failed to read|\berror:', proc.stdout):
                raise RuntimeError(label + ' failed\n' + proc.stdout[-2500:])
            return proc.stdout
        def replay(name, exe, mod):
            log = command([exe, mod], name+' '+mod)
            if name == 'lean4lean' and not re.search(r'checked [1-9]\d* declarations?', log):
                raise RuntimeError(f'No positive replay count for {mod}: {log[-200:]}')
            print(name, mod, 'OK', flush=True)
            return log.strip()
        futures, results = {}, {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for i, m in enumerate(order):
                f = str(src[m].relative_to(ROOT))
                msg = command(['lean','-j2','-DElab.async=false','-DwarningAsError=true',
                               '-o',f[:-5]+'.olean',f], 'compile '+m)
                if 'sorryAx' in msg or 'uses `sorry`' in msg:
                    raise RuntimeError(f'Admission in {m}')
                for names in re.findall(r'depends on axioms: \[([^\]]*)\]', msg):
                    if set(names.split(', ')) - SAFE_AXIOMS:
                        raise RuntimeError(f'Unexpected axioms in {m}: {names}')
                print(f'Built {i+1}/{len(order)} {m}', flush=True)
                for name, exe in checkers.items():
                    futures[pool.submit(replay, name, exe, m)] = (name, m)
                for job in futures:
                    if job.done() and job.exception() is not None:
                        for pending in futures:
                            pending.cancel()
                        job.result()
            for job in as_completed(futures):
                results[futures[job]] = job.result()
        inventory = work / 'InventoryAudit.lean'
        inventory.write_text(audit_source(order))
        audit = command(['lean','-j2','-DElab.async=false','-DwarningAsError=true',
                         inventory.name], 'all declarations axiom audit')
        recorded = re.findall(r'^AXIOMS (\d+) modules (\d+) declarations (\d+) theorems$',
                              audit, re.M)
        if len(recorded) != 1 or int(recorded[0][0]) != len(order) or not all(
                int(n) > 0 for n in recorded[0][1:]):
            raise RuntimeError('No complete axiom audit: ' + audit[-500:])
        verdict = 'AXIOMS %s modules %s declarations %s theorems' % recorded[0]
        print(verdict, flush=True)
        if manifest(inputs()) != before:
            raise RuntimeError('Sources changed during replay')
        lines = [info]
        for m in order:
            f = str(src[m].relative_to(ROOT))
            lines.append(f'{before[f]}  {f}')
            for name in checkers:
                lines.append(f'{m} replayed by {name}')
                if name == 'lean4lean':
                    lines.append(next(x for x in results[name, m].splitlines() if 'checked ' in x))
        lines.append(verdict)
        with tempfile.NamedTemporaryFile('w', dir=out.parent, delete=False) as p:
            p.write('\n'.join(lines)+'\n')
        os.replace(p.name, out)
        print(f'PASS  {len(order)} built, {len(results)} replays')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--new-snapshot', action='store_true', help='verify intentionally changed sources')
    p.add_argument('--check-only', action='store_true', help='only compare the published source inventory')
    p.add_argument('--compile-only', action='store_true')
    p.add_argument('--jobs', type=int, default=2, help='parallel replay processes')
    p.add_argument('--output', help='destination for successful verification log')
    a = p.parse_args()
    if a.check_only and a.new_snapshot:
        p.error('--check-only needs a reference manifest')
    run(a)
