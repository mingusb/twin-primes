import GapResolved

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

def restore (d : ℝ) := d + (0.95500437253125 - FiniteRows.ordinary)

theorem restored :
    1.00001759767*(restore capOld+Bare.ε) < floorP-Bare.ε ∧
    1.00001763420*(restore capNew+Bare.ε) < floorP-Bare.ε ∧
    price*0.000016624746+2*Bare.ε < floorP-restore capNew := by
  norm_num [price,restore,FiniteRows.ordinary,capOld,capNew,floorP,Bare.ε]

theorem changed_budget {s : Losses} {j vv vu uu : ℝ}
    (old : j ≤ 0.95500437253125)
    (a : vv ≤ 0.9999996643091280721933950)
    (b : 1.0371186296614240941626450 ≤ vu)
    (c : uu ≤ 1.2087457078396161907206750) :
    j+unaltered s.v s.u s.f/10^6 ≤ restore capOld ∧
    j+principal vv vu uu+discarded s.v s.u s.f/10^6 ≤ restore capNew := by
  obtain ⟨p,q⟩ := denominators s (le_refl FiniteRows.ordinary) a b c
  unfold restore
  constructor <;> linarith only [old,p,q]

#print axioms loss_share
#print axioms restored
#print axioms changed_budget
end
end PrimeWindows.Gap.Schur
