import PairPrice

/-! Keep Ibarra's product coefficient fixed. The first calculation
only re-evaluates his existing integral. The second adds the disjoint
rectangle using the same product coefficient. -/
namespace Calculator.PairControl
open PrimeWindows PrimeWindows.Benchmark SieveDigits Real Filter
noncomputable section
set_option maxHeartbeats 2800000
def original : ℝ := 5.81637 * exp (-eulerMascheroniConstant)

theorem fixed : Overlap.cap original 0 < 3.187024858489 ∧
    Overlap.cap original PairBand.saving < 3.186386651493 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg,one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  unfold Overlap.cap original
  constructor <;> linarith only [l,area_floor,PairPrice.integral]

theorem reprice (t : CountLimit (Overlap.cap original 0)) :
    CountLimit 3.187024858489 := by
  intro ε p
  filter_upwards [t ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (add_le_add fixed.1.le le_rfl) (forecast_ge x))

theorem extend (t : CountLimit (Overlap.cap original PairBand.saving)) :
    CountLimit 3.186386651493 := by
  intro ε p
  filter_upwards [t ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (add_le_add fixed.2.le le_rfl) (forecast_ge x))

#print axioms fixed
#print axioms reprice
#print axioms extend
end
end Calculator.PairControl
