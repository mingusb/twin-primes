import RootTickets
import RootTrend

namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


open Real

/-- The cap $x^{1/3}$ allows more support than the exponent 0.2866 in the preprint. -/
theorem support_cap {x : ℕ} (hx : 0 < x) :
    (x:ℝ)^(0.2866:ℝ) ≤ ceiling x :=
  rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)

def fee (x : ℕ) (L : ℝ) :=
  (wheel (cutoff x):ℝ) * (2*L/x)
def volumeCost (x : ℕ) := ceiling x * (20*Erase.scale x)^272
def meshCost (x : ℕ) (L : ℝ) := (2*L*20^544) * (log x ^ 545/ceiling x)

theorem expands {x : ℕ} (h : Late x) (L : ℝ) :
    log x*(2*L/x) * (ceiling x*(20*log x)^272)^2 = meshCost x L := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr h.pos
  have c : 0 < ceiling x := by unfold ceiling; positivity
  have k : ceiling x ^ 3 = x := by
    unfold ceiling
    rw [← Real.rpow_mul_natCast xp.le,show (1/3:ℝ)*(↑(3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  unfold meshCost
  generalize Real.log (x:ℝ) = y
  rw [← k]
  field_simp

theorem fee_bound {x : ℕ} (h : Late x) {L : ℝ} (l : 0 ≤ L) :
    fee x L * volumeCost x ^ 2 ≤ meshCost x L := by
  have a : 0 ≤ Erase.scale x := (positive_scale h.lg).le
  have b := zero_le_one.trans h.lg
  have t := small_scale h.lg
  have c : 0 ≤ ceiling x := by unfold ceiling; positivity
  rw [← expands h]
  unfold fee volumeCost
  have v : (wheel (cutoff x):ℝ) ≤ log x := h.cap
  gcongr

theorem mesh_zero (L : ℝ) :
    Tendsto (fun x : ℕ => meshCost x L) atTop (nhds 0) := by
  have t := (polylog 545 (show (0:ℝ)<1/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,meshCost,ceiling,mul_zero] using t.const_mul (2*L*20^544)

def priceError (x : ℕ) (L K : ℝ) :=
  K^2 * (meshCost x L + 20^34*err (cutoff x))

theorem error_zero (L K : ℝ) :
    Tendsto (fun x : ℕ => priceError x L K) atTop (nhds 0) := by
  simpa only [priceError,mul_zero,add_zero] using
    ((mesh_zero L).add (err_vanish.const_mul (20^34))).const_mul (K^2)

#print axioms fee_bound
#print axioms error_zero

end
end PrimeWindows.Gap.RootBasis
