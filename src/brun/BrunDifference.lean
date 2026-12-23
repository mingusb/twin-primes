import Comparable

/-! Keep the series as an actual sum. There is no upper-bound premise on it. -/
namespace PrimeWindows.Brun
open Table19 checks
noncomputable section
set_option maxHeartbeats 2000000

def common := ∑' n, paidTerm n
def gu (r : ℝ) := 1.841588849672815589536930000000 + r
def fine (r : ℝ) := 1.841558968432889135581357196149 + r

theorem difference (r : ℝ) : gu r - fine r = 0.000029881239926453955572803851 := by
  unfold gu fine
  ring

theorem uniform (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    brun ≤ fine common ∧
    brun + 0.000029881239926453955572803851 ≤ gu common := by
  have g : brun ≤ fine common := by
    apply le_trans (with_tail p m x y (r := common) le_rfl)
    exact add_le_add (by norm_num) (le_refl _)
  exact ⟨g,by linarith only [g, difference common]⟩

theorem exact_cut (r : ℝ) :
    fine r < 2.0760116452 ↔ r < 0.234452676767110864418642803851 := by
  unfold fine
  constructor <;> intro h <;> linarith only [h]

theorem credit_only :
    (1841801728583884083884851725930:ℝ)/10^30 - (reprice dFull1:ℝ)/10^30 =
    1.841558968432889135581357196149 := by
  rw [fineFull1]
  norm_num

#print axioms difference
#print axioms uniform
#print axioms exact_cut
#print axioms credit_only
end
end PrimeWindows.Brun
