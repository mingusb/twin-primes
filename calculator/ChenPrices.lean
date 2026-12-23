import ChenRefine

/-! Exact prices for the local-level sweep. A cap applies separately at
every point. No assertion on the distribution of primes is made here. -/
namespace Calculator.ChenBridge.Triangle.Capped
open Aggregate.Price

def localLevel (τ : ℚ) (p : Pt) := min (maxLevel p) τ
def vertex (τ : ℚ) (p : Pt) := 2/(p.1*p.2*(1-p.1-p.2)*localLevel τ p)
def cost (τ : ℚ) (T : Tri) :=
  |jac T| / 2 * (vertex τ T.1 + vertex τ T.2.1 + vertex τ T.2.2)/3
def total (τ : ℚ) (k : ℕ) := ((refineTiles k).map (cost τ)).sum

set_option maxHeartbeats 10000000 in
theorem mesh80 : (refineTiles 2).all admissible = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reduced :
    total (123/200) 2 < 252415575593 / 10^12 ∧
    252415575593 / 10^12 < triplePrice := by decide +kernel

#print axioms mesh80
#print axioms reduced
end Calculator.ChenBridge.Triangle.Capped
