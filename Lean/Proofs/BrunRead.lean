module
public import BrunOneSided

@[expose] public section

namespace PrimeWindows.Brun.Sample
open Table19 Compensated
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
private theorem reading_low {t y : ℝ} (r : |y-1.8347006694414| ≤ 1/10^13)
    (g : |y-t| ≤ 53/10^15*t) :
    1.83470066944120276 < t ∧ t < 1.8347006694416 := by
  constructor <;> linarith only [abs_le.mp r,abs_le.mp g]

theorem precise (h : Four) :
    1.83470066944120276 < partialSum (10^17) ∧ partialSum (10^17) < 1.8347006694416 := by
  obtain ⟨xs,k,y,perm,n,p,r⟩ := h
  have d := stable p (by omega)
  rw [perm.sum_eq,pairs_sum] at d
  have z : allowance k ≤ 53/10^15 := by
    unfold allowance
    linarith only [show (k:ℝ) ≤ 4 by exact_mod_cast n]
  exact reading_low r (d.2.trans (mul_le_mul_of_nonneg_right z d.1))


#print axioms precise
end
end PrimeWindows.Brun.Sample
