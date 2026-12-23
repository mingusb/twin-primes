module
public import GapResolved

@[expose] public section


/-! The score also bounds the loss fraction for the unchanged
Song--Yue weights. A second calculation keeps all their roundoffs
in the ordinary term and only changes the mask estimates. -/
namespace PrimeWindows.Gap.Schur
open Finset Real
noncomputable section
set_option maxHeartbeats 3000000

theorem log_control : Real.log 34 < 3.526361 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 34)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 21)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem insertion : 34*0.2866*Real.log 34/33 < 1.041293 ∧
    34*0.4996*Real.log 34/33 - 1 < 0.815157 := by
  constructor <;> linarith only [log_control]

theorem loss_share {G P : ℝ} (budget : 1 < G)
    (upper : G ≤ 34*0.4996*Real.log 34/33)
    (lower : 1+oldRate ≤ P) :
    (G-P)/(G-1) < 0.999968087 := by
  apply (div_lt_iff₀ (sub_pos.mpr budget)).mpr
  unfold oldRate at lower
  linarith only [insertion.2,upper,lower]




#print axioms loss_share
end
end PrimeWindows.Gap.Schur
