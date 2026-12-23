"""Run, extend, and audit the point registry from the command line."""
import argparse
import functools
import inspect
import measurements
import residue_math
from fact_basis import complete,basis_audit
import bisect
import csv
import io
from pathlib import Path
import sys
from time import perf_counter

from fact_data import (DEFAULT_CACHE, ROOT, TYPES, atomic_file, evaluate,
                       load_panel, rule_versions, digest)
from fact_registry import append_rule,registry
from point_audit import OUTCOME, barred, individual, report, scores,winner


def cli():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command",nargs="?",default="score",choices=["score","add"])
    parser.add_argument("name",nargs="?",help="new registry key")
    parser.add_argument("test",nargs="?",help="measurement function, e.g. fermat")
    parser.add_argument("arguments",nargs="*",help="integers or inclusive ranges, e.g. 3..17")
    parser.add_argument("--yes",help="points for a true result, e.g. prime=1,close=-1")
    parser.add_argument("--no",help="points for a false result, e.g. composite=1")
    parser.add_argument("--exclude-yes",help="types ruled out by a true result, comma separated")
    parser.add_argument("--exclude-no",help="types ruled out by a false result, comma separated")
    parser.add_argument("--registry",type=Path,default=ROOT/"facts.toml")
    parser.add_argument("--registry-only",action="store_true",help="run raw observation list without completing the proven test")
    parser.add_argument("--x",type=int,default=10_000_000,help="X < p ≤ 2X")
    parser.add_argument("--out",type=Path,help="report directory")
    parser.add_argument("--cache",type=Path,default=DEFAULT_CACHE)
    parser.add_argument("--no-cache",action="store_true")
    parser.add_argument("--rows",action="store_true",help="also write a CSV with one row per candidate")
    parser.add_argument("--explain",type=int,nargs="+",help="break down specific candidates n = p+2")
    return parser


def as_csv(records):
    buf = io.StringIO(newline="")
    csv.writer(buf,lineterminator="\n").writerows(records)
    return buf.getvalue().encode()


def explain(i,rows,truth,facts,columns):
    values = [col[i] for col in columns]
    total = scores(facts,values)
    print(f"n={rows[i].n}   p={rows[i].n-2}   actual {TYPES[truth[i]]}   voted {winner(total,barred(facts,values))}")
    print(" ".join(["measurement".ljust(23),"result".rjust(6),*(k.rjust(7) for k in TYPES)]))
    for f,v in zip(facts,values):
        print(" ".join([f.name.ljust(23),OUTCOME[v].rjust(6),*(str(s).rjust(7) for s in f.awards[v])]),"excluded",",".join(TYPES[j] for j in sorted(f.excludes[v])) or "none")
    print(" ".join(["total".ljust(30),*(str(s).rjust(7) for s in total)]))


def run(opt):
    start = perf_counter()
    if not opt.registry.is_file() or opt.registry.is_symlink():
        raise ValueError("registry must be a regular file")
    old = opt.registry.read_text(encoding="utf8")
    raw = old
    if opt.command=="add":
        if not opt.name or not opt.test:
            raise ValueError("use add NAME TEST [ARGS] --yes TYPE=POINTS --no TYPE=POINTS")
        raw = append_rule(old,opt.name,opt.test,opt.arguments,opt.yes,opt.no,opt.exclude_yes,opt.exclude_no)
    elif any((opt.name,opt.test,opt.arguments,opt.yes,opt.no,opt.exclude_yes,opt.exclude_no)):
        raise ValueError("use add to register new facts")
    facts = registry(raw)
    basis=None
    if not opt.registry_only:
        facts,basis=complete(facts,opt.x)
    versions = rule_versions()
    for rule in ("lucas","euler"):
        versions[rule]=digest(versions[rule],inspect.getsource(residue_math))
    cache = None if opt.no_cache else opt.cache
    rows,truth,panel_id,hit = load_panel(opt.x,cache)
    explain_at=[]
    for n in opt.explain or []:
        i = bisect.bisect_left(rows,n,key=lambda r:r.n)
        if i==len(rows) or rows[i].n!=n:
            raise ValueError(f"{n} is outside the loose pool for X={opt.x}")
        explain_at.append(i)
    if len(rows)>100000:
        measurements._small_divisor=functools.lru_cache(maxsize=3*len(rows))(measurements._small_divisor.__wrapped__)
    columns=[]
    reused=0
    for f in facts:
        column,cached = evaluate(f,rows,panel_id,versions,cache)
        columns.append(column)
        reused+=int(cached)
    result=report(facts,columns,truth)
    exact=types=None
    if basis:
        audited,exact,types=basis_audit(opt.x,rows,truth,columns,basis)
        result.update(audited)
    measurements._small_divisor.cache_clear()
    loose=len(rows)
    strict=sum(r.strict for r in rows)
    result["window"]=[("X","loose","strict","baseline_points","twins","facts","registry_sha256","panel_id"),
                      (opt.x,loose,strict,20*strict-loose,truth.count(0),len(facts),digest(raw),panel_id)]
    out=opt.out or opt.registry.parent/("registry_only_results" if opt.registry_only else "fact_results")/str(opt.x)
    result["schedule"]=[("fact","test","arguments","outcome","excluded",*TYPES)]
    for f in facts:
        for j in (1,2):
            result["schedule"].append((f.name,f.test," ".join(map(str,f.args)),OUTCOME[j]," ".join(TYPES[i] for i in sorted(f.excludes[j])),*f.awards[j]))
    if opt.rows:
        result["candidates"]=individual(rows,truth,columns,facts,exact,types)
    if opt.registry.read_text(encoding="utf8")!=old:
        raise ValueError("registry changed during this run, retry")
    if raw!=old:
        atomic_file(opt.registry,raw.encode())
    for name,records in result.items():
        atomic_file(out/(name+".csv"),as_csv(records))
    if not opt.rows and (out/"candidates.csv").is_file():
        print("Existing candidates.csv was not refreshed. Use --rows to replace it.",file=sys.stderr)
    print(f"X={opt.x:,}  candidates {loose:,}  strict {strict:,}  baseline {20*strict-loose:+,}")
    print(f"{len(facts)} facts, {len(facts)-reused} evaluated, {reused} reused, panel {'cached' if hit else 'built'}")
    if basis:
        print(f"Exact binary rule: b={basis[3]}, {len(basis[1])} prime bases ({basis[2]}), {sum(exact):,} accepted.")
    print("actual       number  correct     ties    wrong conflicts   false_exclusions")
    for t,n,right,tie,bad,conflict,veto,*_ in result["summary"][1:]:
        print(f"{t:<10} {n:8,} {right:8,} {tie:8,} {bad:8,} {conflict:9,} {veto:18,}")
    for name,across,pc in result["overlap"][1:]:
        print(f"{name}   unresolved cross-type pairs {across:,}   prime vs composite {pc:,}")
    for i in explain_at:
        explain(i,rows,truth,facts,columns)
    print(f"{perf_counter()-start:.3f} s   {out}")
    return result


if __name__=="__main__":
    p=cli()
    try:
        run(p.parse_args())
    except (ValueError,ArithmeticError,OSError) as exc:
        p.error(str(exc))
