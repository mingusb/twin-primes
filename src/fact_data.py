"""Build the two-cutoff population. Factor labels are validation data only."""
import ast
import hashlib
import inspect
import os
from pathlib import Path
import struct
import tempfile
import zlib
from math import isqrt

import measurements
import residue_math
import cutoff_scan
from measurements import Observation

TYPES = ("prime", "close", "wide", "three", "four")
GROUPS = {"composite": TYPES[1:], "two": TYPES[1:3], "many": TYPES[3:]}
ROOT = Path(__file__).resolve().parent
DEFAULT_CACHE = ROOT / ".fact-cache"


def digest(*items):
    h = hashlib.sha256()
    for obj in items:
        data = obj if isinstance(obj, bytes) else str(obj).encode()
        h.update(len(data).to_bytes(8, 'little'))
        h.update(data)
    return h.hexdigest()


def atomic_file(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
            f.flush()
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp,path)
    finally:
        tmp.unlink(missing_ok=True)


def cached(directory, key, produce):
    if directory is None:
        return produce(), False
    p = directory / key
    try:
        s = p.read_bytes()
        raw = zlib.decompress(s[32:])
        if hashlib.sha256(key.encode()+raw).digest() == s[:32]:
            return raw, True
    except (FileNotFoundError, zlib.error):
        pass
    raw = produce()
    atomic_file(p,hashlib.sha256(key.encode()+raw).digest()+zlib.compress(raw,1))
    return raw, False


def label(n, small_primes):
    """Count factors with multiplicity, independently of the cutoff sieve."""
    parts = []
    m = n
    for q in small_primes:
        if q*q > m:
            break
        while m % q == 0:
            parts.append(q)
            m //= q
    if m > 1:
        parts.append(m)
    if len(parts) == 2:
        q,r = parts
        return 1 if r**100 <= q**100*n else 2
    if len(parts) not in (1,3,4):
        raise ValueError(f"invalid candidate {n}: {parts}")
    return 0 if len(parts)==1 else len(parts)


def panel(x):
    if x < 1:
        raise ValueError("X must be positive")
    end = 2*x+2
    prime = cutoff_scan.primes_up_to(2*x)
    tiny = [q for q in range(2,isqrt(end)+1) if prime[q]]
    loose = bytearray([1])*(end+1)
    strict = loose.copy()
    for q in tiny:
        if q**5 <= end:
            loose[q::q] = bytes(end//q)
        if q**200 > end**99:
            break
        hit = cutoff_scan.first_removed(q,end)
        if hit <= end:
            strict[hit::q] = bytes((end-hit)//q+1)
    # Build the rows used by the tests before computing any outcome labels.
    rows = [Observation(p+2, bool(strict[p+2])) for p in range(x+1,2*x+1)
            if prime[p] and loose[p+2]]
    truth = bytes(label(row.n,tiny) for row in rows)
    if not all(row.strict == (cat in (0,1)) for row,cat in zip(rows,truth)):
        raise ArithmeticError("cutoff sieve and independent factorizations disagree")
    return rows, truth


def load_panel(x, cache=DEFAULT_CACHE):
    layout = struct.Struct("<QBB")
    def build():
        rows, truth = panel(x)
        return b"".join(layout.pack(row.n,row.strict,cat) for row,cat in zip(rows,truth))
    # Only code that can change the cohort or labels belongs in the panel key.
    key = digest("panel-v2",x,layout.format,TYPES,*(inspect.getsource(f) for f in
                 (panel,label,Observation,cutoff_scan.primes_up_to,cutoff_scan.first_removed,build)))
    raw,hit = cached(cache,key,build)
    if len(raw) % layout.size:
        raise ValueError("truncated panel")
    rows,truth = [],bytearray()
    for n,strict,cat in layout.iter_unpack(raw):
        if not (x+2 < n <= 2*x+2 and cat < len(TYPES) and strict == int(cat in (0,1))):
            raise ValueError("corrupt panel or inconsistent truth label")
        if rows and rows[-1].n >= n:
            raise ValueError("unsorted or repeated panel input")
        rows.append(Observation(n,bool(strict)))
        truth.append(cat)
    return rows, bytes(truth), key, hit


def rule_versions():
    """Hash each test with its helpers. Adding an independent test preserves previous columns."""
    module = ast.parse(inspect.getsource(measurements))
    tests = {fn.name[5:]: fn for fn in module.body
             if isinstance(fn,ast.FunctionDef) and fn.name.startswith("test_")}
    helpers = digest(*(ast.dump(fn) for fn in module.body if fn not in tests.values()))
    # A test may call another named test. Include its implementation too.
    def material(name,seen):
        if name in seen:
            return ""
        seen.add(name)
        node = tests[name]
        links = sorted({n.id[5:] for n in ast.walk(node) if isinstance(n,ast.Name)
                        and n.id.startswith("test_") and n.id[5:] in tests})
        imported = [n.module for n in ast.walk(node) if isinstance(n,ast.ImportFrom)]
        extra = inspect.getsource(residue_math) if "residue_math" in imported else ""
        return digest(ast.dump(node),extra,*(material(d,seen) for d in links))
    return {name: digest(helpers,material(name,set())) for name in tests}


def evaluate(fact, rows, panel_id, versions, cache):
    def measure():
        fn = getattr(measurements, "test_"+fact.test)
        column = bytearray()
        for row in rows:
            v = fn(row,*fact.args)
            if v is not None and type(v) is not bool:
                raise ValueError(f"{fact.name} must return bool or None")
            column.append(0 if v is None else (1 if v else 2))
        return bytes(column)
    key = digest("column-v2",panel_id,versions[fact.test],fact.test,fact.args,inspect.getsource(measure))
    data,hit = cached(cache,key,measure)
    if len(data)!=len(rows):
        raise ValueError("wrong column length")
    if data.translate(None,b"\x00\x01\x02"):
        raise ValueError("unknown observation code")
    return data,hit
