"""Build a small proof term per strip. The Lean kernel recomputes every cell."""
from pathlib import Path

N = 5040

def value(i,j):
    k = N-i-j
    axes = [(i,i+1),(j,j+1),(k-2,k)]
    d = max(min(5*(N-v),2*N+3*u) for u,v in axes)
    e = max([d]+[min(5*(N-v-1050),2*N+3*u+3024) for u,v in axes])
    z = max(0,e-3*N)
    wall = 5*N*10**9*z*z//((N+z)*(2*N+z)*(3*N+z))
    quote = max(wall,3250686800-(10**10*N+d-1)//d)
    return 10000*N*quote//((i+1)*(j+1)*k)

def strip(i,q):
    return sum(value(i,j) for j in range(max(i+1,q), (N-i-3)//2+1))

head = """import UnionPrice
namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000

theorem split (a b c q : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    total a c q = total a b q + total b c q := by
  have e : List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
    have h := List.range'_append_1 (s:=a) (m:=b-a) (n:=c-b)
    rwa [show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at h
  unfold total
  rw [← e,List.map_append,List.sum_append]

attribute [local irreducible] total

theorem piece {a b c q v w z : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (f : total a b q = v) (g : total b c q = w) (e : v + w = z) :
    total a c q = z :=
  (split a b c q ab bc).trans ((congrArg₂ Nat.add f g).trans e)
"""
namespace = "PrimeWindows.Regions.UnionPrice"
out = [head]
imports = []
path = Path(__file__).parent
all_ticks = 0
for row,a,c,q in [(12,420,1680,1680),(13,700,1440,1440),(14,1440,1680,0)]:
    blocks = []
    subtotal = 0
    for b in range(a,c,16):
        if (b-a) % 64 == 0:
            mod = f"UnionTick{row}x{b:04}"
            imports.append("import "+mod)
            batch = ["import UnionPrice", "namespace "+namespace,
                     "set_option maxRecDepth 8000","set_option maxHeartbeats 28000000"]
        h = min(b+16,c)
        v = sum(strip(i,q) for i in range(b,h))
        batch.append(f"theorem r{row}_{b} : total {b} {h} {q} = {v} := by decide +kernel")
        if h==c or (h-a)%64==0:
            (path / (mod + ".lean")).write_text("\n".join(batch+["end "+namespace,""]))
        blocks.append((b,h,v))
        subtotal += v
    def reduce(parts):
        if len(parts)==1:
            return f"r{row}_{parts[0][0]}"
        mid = len(parts)//2
        left, right = reduce(parts[:mid]), reduce(parts[mid:])
        x, y, z = parts[0][0],parts[mid][0],parts[-1][1]
        val = sum(r for _,_,r in parts)
        sub = sum(r for _,_,r in parts[:mid])
        name = f"row{row}" if len(parts)==len(blocks) else f"r{row}_{x}_{z}"
        out.append(f"theorem {name} : total {x} {z} {q} = {val} :=\n"
                   f"  @piece {x} {y} {z} {q} {sub} {val-sub} {val} (by decide) (by decide) {left} {right} (by decide)")
        return name
    reduce(blocks)
    all_ticks += (2 if row == 14 else 1) * subtotal
out.append("#print axioms row12\n#print axioms row13\n#print axioms row14\nend PrimeWindows.Regions.UnionPrice\n")
Path(__file__).with_name("UnionTicks.lean").write_text("\n".join(imports+out))
print("Doubled final row included:", all_ticks)
