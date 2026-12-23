import SwitchPlan

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

namespace FeePlan
variable (l : FeePlan x)
def principal (a : Choice) :=
  (∑ n ∈ l.pages, l.unpaid a n) + l.totalAt (fun k => sweep k expected)
def cost := ∑ i ∈ l.indices, |l.coeff i| * ((x:ℝ)+(l.kern i).y)
def valid (ε : ℝ) := ∀ i ∈ l.indices, Testable (l.kern i) ε

theorem all_prices (d : AP) (e : 0 < z) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ l : FeePlan x, l.valid z → ∀ a : Choice,
      due a x ≤ l.principal a + l.cost/(log x)^B := by
  filter_upwards [all_scales d e B] with x h
  intro l w a
  apply (l.fee_cover a).trans
  unfold principal cost totalAt
  rw [add_assoc,sum_div,←sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  dsimp only
  rw [separate,mul_add,add_le_add_iff_left,mul_div_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ (w i hi)) (abs_nonneg _)

/-- All missing or duplicate contributions are charged in the principal.
Outside coefficients may have either sign. -/
def Route (a : Choice) (c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ j : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ l : FeePlan x, l.valid ε ∧
      l.principal a ≤ (c+δ)*forecast x ∧ l.cost ≤ x*(log x)^j

theorem from_route (h : AP) {a : Choice} {c : ℝ} (u : Route a c) :
    TwinCharge.up (due a) c := by
  intro ε p
  have e : 0 < ε/2 := by positivity
  obtain ⟨t,v,j,m⟩ := u (ε/2) e
  filter_upwards [m,all_prices h v (j+3),normalized e j] with x g r f
  obtain ⟨l,w,z,b⟩ := g
  apply (r l w a).trans
  linarith only [f _ b,z]

theorem upper (h : AP) (u : Route .upper (priceNew K))
    (p : TwinCharge.up signed20 net20) :
    CountLimit (Overlap.cap K (PairBand.saving+DoubleSieve.credit)) :=
  count_from_two p (from_route h u)

theorem lower (h : AP) (u : Route .lower bill21)
    (p : ChenCharge.low marked 10.59552783) : LargePool 1.288402127014254 :=
  pool_from_two p (b:=bill21) (from_route h u) (by linarith only [price21_cut])

end FeePlan

#print axioms FeePlan.upper
#print axioms FeePlan.lower

end
end Calculator.Switching
