"""Generate ordinary Lean proofs from the published Chaffin block counts.

Each leaf contains up to 1024 unsigned counts and two candidate totals.
Lean computes both totals with decide +kernel. Adjacent intervals must
meet exactly. Neither the generator nor the candidates are trusted by Lean.
The empirical truth of the counts is a separate assumption.
"""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from reconstruct import K, ROW, normalize, interval, require

CHUNK = 1024
LEAVES = 32
HEADER = 'open PrimeWindows.checks\nnamespace Table19\nset_option maxHeartbeats 5000000\nset_option maxRecDepth 30000\n'
END = 'end Table19\n'

@dataclass(frozen=True)
class Part:
    name: str
    a: int
    b: int
    low: int
    high: int

    def statement(self,u,v):
        return f'theorem ok{self.name} : Checked {u} {v} d{self.name} {self.a} {self.b} {self.low} {self.high} :=\n'

def read_rows(path):
    with path.open('rb') as f:
        while buf := f.read(ROW.size * 32768):
            yield from ROW.iter_unpack(buf)

def chunks(source):
    rows = []
    for a,b,n,z in source:
        if rows and (len(rows) == CHUNK or b-a != rows[0][1]-rows[0][0]):
            yield rows
            rows = []
        rows.append((a,b,n,z))
    if rows:
        yield rows

def leaf(rows,u,v,name):
    low = high = 0
    x,y = u*u,v*v
    a0,w = rows[0][0],rows[0][1]-rows[0][0]
    packed = bytearray()
    for i,(a,b,n,z) in enumerate(rows):
        require(a==a0+w*i and b==a+w,'run width')
        packed.extend(n.to_bytes(4,'little'))
        r = max(a+z,min(b-z,u))
        low += 2*K*n*(r*r+x)//r
        d = (a-1)*(b-1)
        r = a+z if d<=y else b-z
        high += (2*K*n*((a+b-1-r)*y+r*d)+d-1)//d
    p = Part(name,a0,rows[-1][1],low,high)
    bits = int.from_bytes(packed,'little')
    return p, (f'def r{name} := counts {len(rows)} 0x{bits:x}\n'
               f'def d{name} := Book.run {a0} {w} r{name}\n' + p.statement(u,v) +
               f'  Checked.run (ns := r{name}) (w := {w}) (by decide +kernel) (by decide +kernel)\n')

def tree(parts,u,v,name):
    if len(parts)==1:
        p = parts[0]
        q = Part(name,p.a,p.b,p.low,p.high)
        return q, f'def d{name} := d{p.name}\n'+q.statement(u,v)+f'  ok{p.name}\n'
    mid = len(parts)//2
    def child(lst,tag):
        if len(lst)==1:
            return lst[0],''
        return tree(lst,u,v,name+tag)
    p,left = child(parts[:mid],'L')
    q,right = child(parts[mid:],'R')
    require(p.b==q.a,'gap')
    t = Part(name,p.a,q.b,p.low+q.low,p.high+q.high)
    return t, (left+right+f'def d{name} := Book.join d{p.name} d{q.name}\n'
               + t.statement(u,v) + f'  Checked.join ok{p.name} ok{q.name}\n')

def write_if_changed(file,content):
    if not file.exists() or file.read_text()!=content:
        file.write_text(content)

def generate(ds,root,out):
    manifest = []
    modules = []
    for g,d in enumerate(ds):
        u,v = d['u'],d['v']
        group = []
        leaves = []
        def store():
            name = f'S{g}G{len(group):04}'
            p,branch = tree([e[0] for e in leaves],u,v,name)
            group.append(p)
            mod = 'Tally'+name
            file = out/(mod+'.lean')
            text = 'import BrunKernel\n'+HEADER+''.join(e[1] for e in leaves)+branch+END
            write_if_changed(file,text)
            modules.append(mod)
            leaves.clear()
        for i,rows in enumerate(chunks(read_rows(root/str(g)))):
            leaves.append(leaf(rows,u,v,f'L{g}X{i:05}'))
            if len(leaves)==LEAVES:
                store()
        if leaves:
            store()
        p,code = tree(group,u,v,f'Full{g}')
        require((p.a,p.b,p.low,p.high)==tuple(d[k] for k in ('start','stop','loBill','hiBill')),'full sum')
        manifest.append(code)
        print(p,flush=True)
    imports = ''.join(f'import {m}\n' for m in modules)
    content = imports+HEADER+''.join(manifest)+'#print axioms okFull0\n#print axioms okFull1\n'+END
    write_if_changed(out/'Table19.lean',content)
    write_if_changed(out/'index.json',json.dumps(modules,indent=2)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',type=Path)
    parser.add_argument('out',type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=args.out) as tmp:
        root = Path(tmp)
        lines,hits,box,span = normalize(args.file,root)
        ds = [interval(root,g,box[g],span[g]) for g in range(2)]
        generate(ds,root,args.out)
