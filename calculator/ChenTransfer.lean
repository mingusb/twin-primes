import ChenCoverage
import ChenSieve

/-! The interface to analytic number theory. These statements are
premises. Their prices are actual integrals over the factor regions.
The conversion to the three numerical bounds is kernel-checked. -/
namespace Calculator.ChenBridge.Transfer
open PrimeWindows.Benchmark Filter Mesh Sieve
noncomputable section

def baseline : ℝ := 7/2 * Real.log 3 - Costs.removalMass

/-- Signed realization over arbitrary admitted finite patches in the two
chambers. The main term and the discrepancy on primes are separate. -/
def Signed (F : ℝ → ℝ) : Prop :=
  ∀ (s t : Finset Key) (d e : Key → ℝ), Legal true s d → Legal false t e →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ l : Lower X,
    (baseline + correction F true s d + correction F false t e - ε)*forecast X ≤
      lowerMain l ∧ -(ε*forecast X) ≤ lowerError l

theorem lower_price {F : ℝ → ℝ} (cf : Continuous F) (rule : Decay.Law F) :
    survivorPrice ≤ baseline + correction F true (patch true) (step true) +
      correction F false (patch false) (step false) := by
  unfold baseline survivorPrice
  rw [Costs.removal_value]
  linarith only [Mesh.grid_lower cf rule]

theorem signed_transfer {F : ℝ → ℝ} (cf : Continuous F) (rule : Decay.Law F)
    (p : Signed F) : pricedLower := by
  intro ε pos
  filter_upwards [p _ _ _ _ (legal true) (legal false) ε pos] with X h
  obtain ⟨l,m,e⟩ := h
  exact ⟨l,(mul_le_mul_of_nonneg_right (sub_le_sub (lower_price cf rule) (le_refl ε))
    (forecast_ge X)).trans m,e⟩

theorem weaken {c d : ℝ} {S : ℕ → Finset ℕ} (le : c ≤ d)
    (p : priced S c) : priced S d := by
  intro ε pos
  filter_upwards [p ε pos] with X h
  obtain ⟨n,b,hit,m,e⟩ := h
  exact ⟨n,b,hit,m.trans (mul_le_mul_of_nonneg_right (by linarith only [le])
    (forecast_ge X)),e⟩

theorem all_three {F : ℝ → ℝ} (cf : Continuous F) (rule : Decay.Law F)
    (s : Signed F) (t : priced tripleSet Triangle.mass)
    (c : priced Local.strip Costs.closeMass) : Inputs := by
  rw [Costs.close_value] at c
  exact three_estimates (signed_transfer cf rule s) (weaken Triangle.total_le t) c

theorem ratio {F : ℝ → ℝ} (cf : Continuous F) (rule : Decay.Law F)
    (s : Signed F) (t : priced tripleSet Triangle.mass)
    (c : priced Local.strip Costs.closeMass) :
    ∀ᶠ X : ℕ in atTop, 5*ShiftTest.nearCount X < G X :=
  close_lt (all_three cf rule s t c)

#print axioms lower_price
#print axioms all_three
#print axioms ratio
end
end Calculator.ChenBridge.Transfer
