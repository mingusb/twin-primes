module
public import SwitchBudget

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge ChenCharge SharpRows SieveDigits Overlap PrimeWindows.Regions.UnionPrice
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

def base20 : ℝ := 3.185213571783774282

theorem discount : Overlap.cap K (PairBand.saving+DoubleSieve.credit) < base20 := by
  have h := PairPrice.ceiling
  unfold Overlap.cap at *
  unfold base20
  linarith only [h,DoubleSieve.profit]

theorem combined (v : Alternative.first) (s : Alternative.extra)
    (r : PairBand.PairSieve) (w : switchedPrice K) : CountLimit base20 := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/2 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,Alternative.combine v s (pair_iff.mpr r) ε h,w ε h,eventually_ge_atTop 1]
    with x m t u z
  have c := cover (trial x).next x
  rw [last x z] at c
  refine le_trans (b:=(Overlap.cap K (PairBand.saving+DoubleSieve.credit)+ε)*forecast x) ?_
    (mul_le_mul_of_nonneg_right (add_le_add discount.le le_rfl) (forecast_ge x))
  unfold Overlap.cap
  unfold TwinCharge.base at t
  unfold TwinCharge.mass at u
  linarith only [m,t,u,c,mul_nonneg h.le (forecast_ge x)]

def Boxes20 := Affordable .moved (K*TwinCharge.mass)
def Boxes21 :=
  Affordable (.row r12 (Or.inl rfl)) (K*Triple.mass r12-deduction 420 1680 1680) ∧
  Affordable (.row r13 (Or.inr (Or.inl rfl))) (K*Triple.mass r13-deduction 700 1440 1440) ∧
  Affordable (.row r14 (Or.inr (Or.inr rfl))) (K*Triple.mass r14-deduction 1440 1680 0)

theorem price20 (d : AP) (c : Boxes20) : switchedPrice K := from_budget d c

theorem price21 (d : AP) (c : Boxes21) : Cost K denseJ := by
  have r : Triple.Price r12 K (deduction 420 1680 1680) := from_budget d c.1
  have s : Triple.Price r13 K (deduction 700 1440 1440) := from_budget d c.2.1
  have t : Triple.Price r14 K (deduction 1440 1680 0) := from_budget d c.2.2
  exact cheaper (Triple.combine r s t) grid_certificate

theorem together (d : AP) (c : Boxes20) (e : Boxes21)
    (v : Alternative.first) (s : Alternative.extra) (r : PairBand.PairSieve)
    (i : Rows) (t : Ordinary) (q : After ChenCharge.extra (scaled li))
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    CountLimit base20 ∧ LargePool 1.288401377014254 ∧
    SmallPool 0.353237058272697 ∧ Supply 3372 5000 0.00785223522992 :=
  ⟨combined v s r (price20 d c),ChenCharge.shared i t q (price21 d e) a b⟩

#print axioms discount
#print axioms combined
#print axioms price20
#print axioms price21
#print axioms together

end
end Calculator.Switching
