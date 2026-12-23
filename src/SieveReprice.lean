import TableInputs
import FiveCredit

/-! Conditional transfer from the priced sieve components to the three
counting benchmarks. No analytic estimate is introduced as an axiom.
The signed and nonnegative parts use exactly the same five cuts. -/
namespace PrimeWindows.Reprice
open PrimeWindows.Benchmark PrimeWindows.TwinBins Filter
noncomputable section

def cuts (x : ℕ) (h : 1 < x) : Cuts :=
  let H : 1 ≤ (x:ℝ) := by exact_mod_cast h.le
  ⟨(x:ℝ)^(0.12313:ℝ),(x:ℝ)^(0.163:ℝ),(x:ℝ)^(0.210:ℝ),
   (x:ℝ)^(0.26231:ℝ),(x:ℝ)^(0.27420:ℝ),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num)⟩

def signedCap : ℝ := 15.430528360332 + 0.003450184851 + 5/10^10 -
  2*(0.032613540979+0.011307568449+0.031272407291+0.009975512705)

def costCap : ℝ := 3.237328*0.192421369233 - 0.002161393113

theorem counted :
    costCap ≤ 0.620769693304 ∧ (signedCap+costCap)/5 ≤ 3.176882036028 ∧
    (signedCap+costCap)/5 < 3.176883 := by norm_num [costCap,signedCap]

def SignedEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ h : 1 < x,
    signed (cuts x h) x ≤ (signedCap+η)*forecast x

def RepairEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ h : 1 < x,
    payment (cuts x h) x ≤ (costCap+η)*forecast x

theorem ceiling (a : SignedEstimate) (b : RepairEstimate) : CountLimit 3.176883 := by
  intro ε e
  have pos : 0 < ε/2 := by positivity
  have init := initial_cost (d:=1-0.27420) pos (by norm_num) (by norm_num)
  rw [sub_sub_cancel] at init
  filter_upwards [init,a _ pos,b _ pos,eventually_gt_atTop 1] with x m sa sb h
  have ub := cover (cuts x h) x
  have w : (cuts x h).e = (x:ℝ)^(0.27420:ℝ) := rfl
  rw [w] at ub
  have f := forecast_ge x
  have q : signedCap+costCap ≤ 5 * (3.176883:ℝ) := by linarith only [counted.2.2]
  linarith only [ub,m,sa h,sb h,mul_le_mul_of_nonneg_right q f,mul_nonneg e.le f]

structure ThreePrices : Prop where
  p12 : Triple.Price Triple.r12 3.246034 0.010015434209
  p13 : Triple.Price Triple.r13 3.246034 0.008658387887
  p14 : Triple.Price Triple.r14 3.246034 0.000780114490

theorem supply (r : Triple.ChenInput) (m : Triple.MassInput) (p : ThreePrices) :
    LargePool 1.287779 :=
  Triple.lower r m (Triple.combine p.p12 p.p13 p.p14) (by norm_num)
    (by norm_num [Triple.subtotal])

theorem usable (r : Triple.ChenInput) (m : Triple.MassInput) (p : ThreePrices)
    (u : StripPrice 3 4 3.246034) : SmallPool 0.353953 :=
  PairBand.pool_bound (supply r m p) u (by linarith only [ratio34])

theorem third_price (r : Triple.ChenInput) (m : Triple.MassInput) (p : ThreePrices)
    (u : StripPrice 3 4 3.236490787) : SmallPool 0.356698 :=
  PairBand.pool_bound (supply r m p) u (by linarith only [ratio34])

structure Inputs : Prop where
  signed : SignedEstimate
  payment : RepairEstimate
  base : Triple.ChenInput
  sizes : Triple.MassInput
  prices : ThreePrices
  exclusion : StripPrice 3 4 3.246034

def policy (h : Inputs) : Policy :=
  ⟨3.176883,1.287779,0.353953,3.246034,ceiling h.signed h.payment,
    supply h.base h.sizes h.prices,
    usable h.base h.sizes h.prices h.exclusion,h.exclusion⟩

theorem dominates (h : Inputs) (t : Transfers) :
    (policy h).Better (proposed t) := by
  norm_num [Policy.Better,policy,proposed]

theorem finish (h : Inputs) {ε : ℝ} (e : 0 < ε)
    (need : FiveBudget 3.176883 0.353953 ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve_five (policy h).ceiling (policy h).part e need

#print axioms counted
#print axioms ceiling
#print axioms supply
#print axioms usable
#print axioms third_price
#print axioms dominates
#print axioms finish
end
end PrimeWindows.Reprice
