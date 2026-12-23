#!/usr/bin/env python3
"""Verify the source inventory or check the frozen proof export without rebuilding."""
import argparse
import csv
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / 'Verification'
PERMITTED = {'Classical.choice', 'propext', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def load(p):
    return json.loads(p.read_text(encoding='utf-8'))


def contained(base, rel):
    path = (base / rel).resolve()
    require(path.is_relative_to(base) and path.is_file(), f'Missing file or invalid path: {rel}')
    return path


def inventory():
    files = set()
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        expected, rel = line.split('  ', 1)
        require(rel not in files and digest(contained(ROOT, rel)) == expected, f'Changed file: {rel}')
        files.add(rel)
    sources = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'Proofs').rglob('*.lean')}
    require(sources == {f for f in files if f.startswith('Proofs/') and f.endswith('.lean')},
            'The proof source inventory differs from the manifest.')
    theorems = load(ROOT / 'theorems.json')
    proofmap = load(ROOT / 'proofmap.json')
    claims = [d for section in proofmap.values() for d in section['declarations']]
    require(len(proofmap) == 261 and len(claims) == 2045, 'Unexpected citation count.')
    require(len(theorems) == 2034 and {d['name'] for d in claims} == set(theorems),
            'Unexpected set of theorem names.')
    with (ROOT / 'sources.tsv').open(encoding='utf-8', newline='') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    modules = {row['module']: row['path'] for row in rows}
    require(len(modules) == len(rows) == len(set(modules.values())), 'Duplicate source or module.')
    require(sources == set(modules.values()) | {'Proofs/Solution.lean'}, 'Unexpected modules.')
    for row in rows:
        require(row['path'] == 'Proofs/'+row['module'].replace('.', '/')+'.lean', row['module'])
        require(row['compiled_source_sha256'] == digest(contained(ROOT, row['path'])),
                'Source hash differs for ' + row['module'])
    statements = {}
    for line in (ROOT / 'statements.jsonl').read_text(encoding='utf-8').splitlines():
        item = json.loads(line)
        n = item['name']
        require(n not in statements and item['type'].strip(), 'Bad statement ' + n)
        statements[n] = item['module']
    require(statements == theorems, 'Statement inventory differs from the theorem list.')
    require((RECORDS/'before-dce.checked').read_bytes() == (RECORDS/'all.checked').read_bytes(),
            'The theorem audit changed during pruning.')
    locations = {}
    anchors = {}
    for slug, section in proofmap.items():
        for d in section['declarations']:
            n = d['name']
            location = (d['path'], d['line'])
            require(location == locations.setdefault(n, location), 'Different locations for ' + n)
            anchors.setdefault(n, []).append(slug)
    with (ROOT / 'paper-index.tsv').open(encoding='utf-8', newline='') as f:
        seen = set()
        for row in csv.DictReader(f, delimiter='\t'):
            n = row['declaration']
            require(n not in seen and locations[n] == (row['path'], int(row['line']))
                    and row['anchors'].split(',') == anchors[n], 'Index mismatch for ' + n)
            seen.add(n)
        require(seen == set(theorems), 'Incomplete theorem index.')
    lines = {}
    for n, (path, line) in locations.items():
        if path not in lines:
            lines[path] = contained(ROOT, path).read_text(encoding='utf-8').splitlines()
        require(1 <= line <= len(lines[path]) and re.match(r'theorem\s+(?:\S+\.)?' +
                re.escape(n.split('.')[-1]) + r'(?:\s|:|$)', lines[path][line-1].strip()),
                'Incorrect declaration line for ' + n)
    checked = {}
    for line in (RECORDS / 'all.checked').read_text(encoding='utf-8').splitlines():
        module, name, axioms, _ = line.split('\t')
        require(name not in checked and theorems[name] == module, f'Bad audit row: {name}')
        checked[name] = set(axioms.split(',')) if axioms else set()
        require(checked[name] <= PERMITTED, f'Unexpected axiom: {name}')
    require(set(checked) == set(theorems), 'Missing axiom checks.')
    for d in claims:
        n = d['name']
        require(theorems[n] == d['module'] and d['path'] == modules[theorems[n]]
                and set(d['axioms']) == checked[n], f'Citation mismatch: {n}')
    cmd = load(RECORDS / 'all.command')
    require(cmd[:3] == ['leanexport', 'Solution', '--'] and len(cmd) == len(theorems) + 3
            and set(cmd[3:]) == set(theorems), 'Unexpected export command.')
    require(set(load(RECORDS / 'all.coverage.json')['selected']) == set(theorems),
            'Incomplete exported theorem list.')
    print(f'Checked {len(sources):,} Lean source files and {len(claims):,} references to '
          f'{len(theorems):,} distinct theorems in {len(proofmap)} paper sections.', flush=True)
    return cmd


def check_export(p, frozen):
    if frozen:
        require(digest(p) == (RECORDS / 'all.sha256').read_text().split()[0],
                'Export checksum differs from the published copy.')
    names = {0: ''}
    targets = load(ROOT / 'theorems.json')
    selected = {}
    axioms = set()
    with p.open('rb') as f:
        header = json.loads(next(f))['meta']['lean']
        require(header['version'] == '4.38.0-rc2', 'Wrong Lean export version.')
        for line in f:
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                x = obj.get('str') or obj['num']
                last = x['str'] if 'str' in x else str(x['i'])
                pre = names[x['pre']]
                names[obj['in']] = pre + '.' + last if pre else last
            elif line.startswith((b'{"thm":', b'{"axiom":')):
                kind, decl = next(iter(json.loads(line).items()))
                name = names[decl['name']]
                if kind == 'axiom':
                    axioms.add(name)
                if name in targets:
                    require(kind == 'thm' and name not in selected, f'Expected one proof of {name}')
                    selected[name] = {k: decl[k] for k in ('name', 'type', 'value')}
    require(set(selected) == set(targets), 'Missing theorem(s) in export.')
    require(axioms <= PERMITTED, f'Unexpected axioms: {axioms - PERMITTED}')
    if frozen:
        require(selected == load(RECORDS / 'all.coverage.json')['selected'],
                'Declaration indices differ from the checked export.')
    print(f'Found {len(selected):,} theorems. Axioms: {", ".join(sorted(axioms))}.', flush=True)


def run(cmd, **kwargs):
    subprocess.run(cmd, check=True, cwd=ROOT, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--export', type=Path, help='Check the published .ndjson or .ndjson.zst file')
    mode.add_argument('--rebuild', action='store_true', help='Fetch dependencies, compile and export from source')
    parser.add_argument('--inspect-only', action='store_true', help='Check the export inventory without kernel replay')
    parser.add_argument('--jobs', type=int, help='Parallel workers for con-ron')
    args = parser.parse_args()
    if args.jobs is not None and args.jobs <= 0:
        parser.error('--jobs must be positive')
    cmd = inventory()
    if not args.export and not args.rebuild:
        print('Inventory only. Pass --export FILE or --rebuild to run the proof checkers.')
        return
    with tempfile.TemporaryDirectory(prefix='twin-primes-') as temp:
        p = Path(temp) / 'all.ndjson'
        if args.rebuild:
            run(['lake', 'exe', 'cache', 'get'])
            run(['lake', 'build', 'Solution'])
            with p.open('wb') as stream:
                run(['lake', 'env', *cmd], stdout=stream)
        else:
            original = args.export.resolve(strict=True)
            if original.suffix == '.zst':
                require(shutil.which('zstd'), 'Install zstd to read a compressed export.')
                with p.open('wb') as stream:
                    run(['zstd', '-dc', str(original)], stdout=stream)
            else:
                p = original
        check_export(p, frozen=not args.rebuild)
        if args.inspect_only:
            print('Inventory only. Neither proof checker ran.')
            return
        jobs = [] if args.jobs is None else [f'--jobs={args.jobs}']
        for name in ('con-ron', 'leanchecker-paranoid'):
            require(shutil.which(name), f'Add the Lean 4.38.0-rc2 bin directory to PATH for {name}.')
        run(['con-ron', '--verified', *jobs, str(p)])
        run(['leanchecker-paranoid', '--from-export', str(p)])
        print('Both checkers accepted the export.')


if __name__ == '__main__':
    main()
