module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowMass

@[expose] public section


namespace AnalyticNumberTheory.LargeSieve.PanLow
open Classical Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Positive modulus only.  The coarse log N bound is enough; no arithmetic
or analytic estimate stronger than the existing omega bound is used. -/
theorem primeFactors_card_le_log_of_le {m : ℕ} {X : ℝ}
    (hm : 0 < m) (hmX : (m : ℝ) ≤ X) :
    (m.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * Real.log X := by
  calc
    _ ≤ (Nat.log2 m : ℝ) := by exact_mod_cast card_primeFactors_le_log2 hm
    _ ≤ Real.log (m : ℝ) / Real.log 2 := Real.log2_le_logb m
    _ ≤ Real.log X / Real.log 2 := by
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hm) hmX)
        (Real.log_nonneg (by norm_num))
    _ = _ := by ring



end
end AnalyticNumberTheory.LargeSieve.PanLow