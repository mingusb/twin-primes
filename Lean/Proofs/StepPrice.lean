module
public import StepArea

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def cost (s r : ℝ) := -(∫ w in (2:ℝ)..r-1, f w) +
    (∫ w in 1-1/s..1-1/r, g r w)/2 -
    (6.54/8)*(∫ v in 1/r..1/s, max (4/7) (v/(2-2*v-1/s)) * q s r v)

/-- In the range used in the table, Ibarra's maximum is constant. -/
theorem extendedMultiplier {s r u : ℝ} (hs : 19/8 ≤ s)
    (hu : u ∈ Icc (1/r) (1/s)) : max (4/7) (u/(2-2*u-1/s)) = 4/7 := by
  have su : 1/s ≤ 8/19 := (div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)
  apply max_eq_left
  rw [div_le_iff₀ (by linarith [hu.2] : 0 < 2-2*u-1/s)]
  linarith [hu.2]

def legal (s r : ℚ) := 19/8 ≤ s ∧ s < 3 ∧ 3 ≤ r ∧ r ≤ 4 ∧ 2 ≤ r*(1-1/s)
instance (s r : ℚ) : Decidable (legal s r) := by unfold legal; infer_instance

theorem price (n : ℕ) {s r : ℚ} (hr : legal s r) : (step n s r : ℝ) ≤ cost s r := by
  obtain ⟨sa,sb,ra,rb,rp⟩ := hr
  have ps : 0 < s := by linarith
  have pr : 0 < r := by linarith
  have sr := sb.trans_le ra
  have zs : (0:ℝ) < s := by exact_mod_cast ps
  have zr : (0:ℝ) < r := by exact_mod_cast pr
  have zsr : (s:ℝ) ≤ r := by exact_mod_cast sr.le
  have sa' : (19:ℝ)/8 ≤ s := by
    have t := (Rat.cast_le (K:=ℝ)).mpr sa
    push_cast at t
    exact t
  have ha : 1/2 ≤ 1-1/s := by
    have h : 1/s ≤ 1/2 := (div_le_iff₀ ps).mpr (by linarith)
    linarith
  have hb : 1-1/r < 1 := by linarith [one_div_pos.mpr pr]
  have hc := one_div_lt_one_div_of_lt ps sr
  have a := U_bound n 2 (r-1) le_rfl (by linarith) (by linarith)
  have b := L_bound r n (1-1/s) (1-1/r) pr ha hb (by linarith) rp
  have c := (bounds (r/s) (by rw [le_div_iff₀ ps]; linarith)).2
  have e : (∫ v in 1/(r:ℝ)..1/(s:ℝ),
      max (4/7) (v/(2-2*v-1/s)) * q s r v) = 4/7*(((r:ℝ)+s)*log (r/s)-2*(r-s)) := by
    rw [← last zs zsr,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (one_div_le_one_div_of_le zs zsr)]
    intro v hv
    simp only [extendedMultiplier sa' hv]
  unfold step cost
  rw [e]
  push_cast at a b c ⊢
  linarith only [a,b,mul_le_mul_of_nonneg_left c (add_nonneg zr.le zs.le)]
