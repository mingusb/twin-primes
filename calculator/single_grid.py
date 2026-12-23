"""Exact integer sums on the direct triple mesh. Regenerate SingleTicks.lean."""
def bound(n,a,b,q):
    u=0
    for i in range(a,b):
        for j in range(max(q,i+1),(n-i-3)//2+1):
            k=n-i-j
            z=max(min(5*(n-y),2*n+3*x) for x,y in ((i,i+1),(j,j+1),(k-2,k)))
            u+=n*10000*max(0,(3250686800*z-10**10*n)//z)//((i+1)*(j+1)*k)
    return u

print("""import SinglePrice
namespace PrimeWindows.Regions.SinglePrice
open PrimeWindows.Regions.UnionPrice

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000

theorem split (a b c q : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    total a c q = total a b q + total b c q := by
  have e : List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
    have h := List.range'_append_1 (s:=a) (m:=b-a) (n:=c-b)
    rwa [show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at h
  unfold total
  rw [← e,List.map_append,List.sum_append]



theorem piece {a b c q v w z : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (f : total a b q = v) (g : total b c q = w) (e : v + w = z) :
    total a c q = z :=
  (split a b c q ab bc).trans ((congrArg₂ Nat.add f g).trans e)

""")
def certify(k,a,b,q):
    if b-a <= 16:
        v = bound(5040,a,b,q)
        proof = "by decide +kernel"
    else:
        m = (a+b)//2
        v1, t1 = certify(k,a,m,q)
        v2, t2 = certify(k,m,b,q)
        v = v1+v2
        proof = f"\n  @piece {a} {m} {b} {q} {v1} {v2} {v} (by decide) (by decide) {t1} {t2} (by decide)"
    t=f"p{k}_{a}_{b}"
    print(f"theorem {t} : total {a} {b} {q} = {v} := {proof}")
    return v,t
for k,a,b,q in ((12,420,1680,1680),(13,700,1440,1440),(14,1440,1680,0)):
    v,t = certify(k,a,b,q)
    print(f"theorem row{k} : total {a} {b} {q} = {v} := {t}")
    print(f"#print axioms row{k}")
print('end PrimeWindows.Regions.SinglePrice')
