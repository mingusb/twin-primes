"""Compare compiled, trusted Lean sieves. TOML selects names and data only.

The Lean source of an extension is executable. Review it before building it.
The generated driver has three interfaces: a screen, a factor-column bound
or a window estimate. A screen can run on the predecessor, the cofactor
or both. The program also reports the outcome of merging before counting.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

ROOT=Path(__file__).resolve().parent
NAME=re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
STANDARD={"propext","Classical.choice","Quot.sound","choice"}
SCREENS=("screen","divisors")

@dataclass(frozen=True)
class Item:
    name: str
    source: str
    module: str
    entry: str
    kind: str
    args: tuple = ()
    side: str = "both"

    def __post_init__(self):
        if not all(type(v) is str and v.strip() for v in
                   (self.name,self.source,self.module,self.entry,self.kind,self.side)):
            raise ValueError("Each method needs a name, source, module, entry, kind and side")
        if self.kind not in (*SCREENS,"column","interval"):
            raise ValueError("Expected a screen, divisors, column or interval method")
        if self.side not in ("left","right","both") or (self.side!="both" and self.kind not in SCREENS):
            raise ValueError("Only screens and divisors can be restricted to a side")
        if self.kind=="divisors" and (self.module,self.entry)!=("SieveExchange","SieveExchange.counted"):
            raise ValueError("Divisor menus must refer to SieveExchange.counted")
        if not all(NAME.fullmatch(x) for x in (self.module,self.entry)):
            raise ValueError("Expected qualified Lean names")
        if not isinstance(self.args,(tuple,list)) or any(type(i) is not int or i<0 for i in self.args):
            raise ValueError("Method arguments must be natural numbers")
        object.__setattr__(self,'args',tuple(self.args))

    def term(self):
        return " ".join([self.entry,*map(str,self.args)])

    def tests(self):
        if self.kind=="divisors":
            return "["+",".join("SieveKit.divisor "+str(n) for n in self.args)+"]"
        if self.kind=="screen":
            return "["+self.term()+"]"
        raise ValueError("This entry does not supply a candidate screen")

def validate(methods):
    if not methods or not all(isinstance(m,Item) for m in methods):
        raise ValueError("At least one method is required")
    if len({m.name for m in methods})!=len(methods):
        raise ValueError("Duplicate method name")
    return methods

def load(paths):
    methods=[]
    for path in paths:
        doc=tomllib.loads(Path(path).read_text())
        if set(doc)!={"method"} or not isinstance(doc["method"],list):
            raise ValueError("Use a [[method]] list in each catalog")
        for raw in doc["method"]:
            try:
                methods.append(Item(**raw))
            except TypeError as e:
                raise ValueError(f"Invalid method in {path}") from e
    return validate(methods)

def definitions(methods):
    validate(methods)
    lines=["import "+m for m in dict.fromkeys(["SieveFusion",*[i.module for i in methods]])]
    lines+=["open SieveExchange SieveKit SieveFusion","namespace MineSieve"]
    left,right,custom,cols,whole=[],[],[],[],[]
    for i,m in enumerate(methods):
        name=f"item{i}"
        if m.kind in SCREENS:
            t=f"tests{i}"
            lines.append(f"def {t} : List Screen := {m.tests()}")
            l,r=(t if m.side!="right" else "[]"),(t if m.side!="left" else "[]")
            if l!="[]":
                left.append(l)
            if r!="[]":
                right.append(r)
            lines.append(f"def {name} : Cost := counted {l} {r}")
            cols.append(name)
        elif m.kind=="column":
            lines.append(f"def {name} : Cost := {m.term()}")
            custom.append(name)
            cols.append(name)
        else:
            lines.append(f"def {name} : Method := {m.term()}")
            whole.append(name)
        lines.append(f"#print axioms {name}")
    lines += ["def columns : List Cost := ["+",".join(cols)+"]",
              "def plan : Plan where",
              "  left := "+(" ++ ".join(left) or "[]"),
              "  right := "+(" ++ ".join(right) or "[]"),
              "  columns := ["+",".join(custom)+"]",
              "  windows := ["+",".join(whole)+"]",
              "def result (X y : ℕ) (hx : 3 ≤ X) (hy : y ≤ X+2) : Floor X :=",
              "  plan.report hx y hy","#print axioms result"]
    return lines

def driver(methods,windows,y):
    if not windows or type(y) is not int or y<0 or any(
            type(x) is not int or x<3 or y>x+2 for x in windows):
        raise ValueError("Require X >= 3 and 0 <= y <= X + 2")
    lines=definitions(methods)+[
            "def row (X y : ℕ) (hx : 3 ≤ X) (hy : y ≤ X+2) : List ℕ :=",
            "  [X, size X y, cost plan.joint X y, cost plan.best X y, (result X y hx hy).value] ++",
            "  columns.map (fun c => cost c X y) ++",
            "  plan.windows.map (fun m => match m X hx with | none => 0 | some r => r.value+1)"]
    start=windows[0]
    xs=(f"(List.range' {start} {len(windows)})" if all(x==start+i for i,x in enumerate(windows))
        else str(list(windows)))
    lines+=["def inspectRows (xs : List ℕ) (y : ℕ) : IO Unit := do",
            "  for X in xs do",
            "    if hx : 3 ≤ X then",
            "      if hy : y ≤ X+2 then",
            '        IO.println ("RESULT " ++ toString (row X y hx hy))',
            f"#eval inspectRows {xs} {y}"]
    return "\n".join(lines+["end MineSieve",""])

def environment():
    env=os.environ.copy()
    if not (ROOT/"SieveFusion.olean").is_file():
        if not shutil.which("lake"):
            raise RuntimeError("Build the Lean modules first using Lake or check.sh")
        return ["lake","env","lean"],env
    dirs=[ROOT]
    if (ROOT/".fact-cache/math/Mathlib").is_dir():
        dirs.append(ROOT/".fact-cache/math")
    tools=ROOT.parents[3]/".tools"/"bell-lean" if len(ROOT.parents)>=4 else None
    if tools and (tools/"lean-4.36.0-linux/bin/lean").is_file():
        env["PATH"]=str(tools/"lean-4.36.0-linux/bin")+os.pathsep+env["PATH"]
        dirs.extend(sorted((tools/"packages").glob("*/.lake/build/lib/lean")))
    env["LEAN_PATH"]=os.pathsep.join([str(p) for p in dirs]+[env.get("LEAN_PATH","")])
    return ["lean"],env

def audit(log,methods):
    found=set()
    for name,deps in re.findall(r"'MineSieve\.(\w+)' depends on axioms: \[([^\]]*)\]",log):
        unknown=set(deps.replace(","," ").split())-STANDARD
        if unknown:
            raise RuntimeError(f"{name} uses unexpected axioms: {sorted(unknown)}")
        found.add(name)
    found.update(re.findall(r"'MineSieve\.(\w+)' does not depend on any axioms",log))
    expected={"result"}|{f"item{i}" for i in range(len(methods))}
    if found != expected:
        raise RuntimeError("Missing or unexpected dependency audits: "+str(expected^found))

def invoke(script,methods):
    cmd,env=environment()
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"Trial.lean"
        path.write_text(script)
        p=subprocess.run(cmd+["-j2","-DElab.async=false","-DwarningAsError=true",str(path)],
                         env=env,cwd=ROOT,capture_output=True,text=True)
    if p.returncode:
        raise RuntimeError((p.stderr+p.stdout)[:1800])
    audit(p.stdout,methods)
    return p.stdout

def evaluate(methods,windows,y=1):
    log=invoke(driver(methods,windows,y),methods)
    data=[json.loads(s[7:]) for s in log.splitlines() if s.startswith("RESULT ")]
    cols=[m.name for m in methods if m.kind!="interval"]
    whole=[m.name for m in methods if m.kind=="interval"]
    results=[]
    for x,values in zip(windows,data,strict=True):
        if len(values)!=len(methods)+5 or values[0]!=x or any(type(k) is not int or k<0 for k in values):
            raise RuntimeError("Bad row from Lean")
        _,size,joint,upper,lower,*amounts=values
        costs=dict(zip(cols,amounts[:len(cols)],strict=True))
        bounds={k:(v-1 if v else None) for k,v in zip(whole,amounts[len(cols):],strict=True)}
        if upper>min([joint,*costs.values()]) or lower!=max([0,size-upper]+[v or 0 for v in bounds.values()]):
            raise RuntimeError("Inconsistent certified counts")
        results.append(dict(X=x,y=y,pool=size,upper_by_method=costs,
                            product_upper=joint,combined_upper=upper,
                            interval_floors=bounds,twin_floor=lower))
    return results

def screen_masks(methods,limit):
    """Use each Lean screen directly. Index zero is a dummy. Inputs start at 2."""
    if type(limit) is not int or limit<2 or any(m.kind not in SCREENS for m in methods):
        raise ValueError("The prefix implementation needs public screens and a positive limit")
    with tempfile.TemporaryDirectory() as d:
        lines=definitions(methods)+[
            "def exportTests (path : System.FilePath) (ts : List Screen) (limit : ℕ) : IO Unit := do",
            "  let mut buf := ByteArray.emptyWithCapacity (limit+1)",
            "  for n in [0:limit+1] do",
            "    let b := if n ≤ 1 then false else ts.all fun t => t.keep n",
            "    buf := buf.push (if b then 1 else 0)",
            "  IO.FS.writeBinFile path buf"]
        for i in range(len(methods)):
            lines.append(f'#eval exportTests {json.dumps(str(Path(d)/str(i)))} tests{i} {limit}')
        invoke("\n".join(lines+["end MineSieve",""]),methods)
        data=[(Path(d)/str(i)).read_bytes() for i in range(len(methods))]
        if any(len(b)!=limit+1 or b.translate(None,b'\x00\x01') for b in data):
            raise RuntimeError("Malformed Lean screen mask")
        return data

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X",nargs="+",type=int)
    parser.add_argument("--y",type=int,default=1)
    parser.add_argument("--catalog",type=Path,default=ROOT/"sieves.toml")
    parser.add_argument("--add",type=Path,action="append",default=[])
    args=parser.parse_args()
    methods=load([args.catalog,*args.add])
    rows=evaluate(methods,args.X,args.y)
    print(json.dumps(dict(sources={i.name:i.source for i in methods},results=rows),indent=2))

if __name__=="__main__":
    main()
