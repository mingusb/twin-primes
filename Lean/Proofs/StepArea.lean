module
public import StepBounds

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


theorem U_bound (n : ℕ) (a b : ℚ) (ha : 2 ≤ a) (hb : b ≤ 3) (le : a ≤ b) :
    (∫ w in (a:ℝ)..b, f w) ≤ (U n a b : ℝ) := by
  induction n generalizing a b with
  | zero =>
    have h := upper (a:=(a:ℝ)) (b:=(b:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast le)
    have t := (bounds ((a+b)/2-1) (by linarith)).2
    simp only [U]
    push_cast at t ⊢
    refine h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t ?_) ?_)
    · have : (2:ℝ) ≤ a := by exact_mod_cast ha
      have : (a:ℝ) ≤ b := by exact_mod_cast le
      linarith
    exact sub_nonneg.mpr (by exact_mod_cast le)
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by unfold m; linarith
    have mb : m ≤ b := by unfold m; linarith
    have sum := add_le_add (ih a m ha (mb.trans hb) am) (ih m b (ha.trans am) hb mb)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (fi (by exact_mod_cast ha) (by exact_mod_cast am))
      (fi (by exact_mod_cast ha.trans am) (by exact_mod_cast mb))] at sum
    rw [U,Rat.cast_add]
    exact sum

theorem half {a : ℚ} (h : 1/2 ≤ a) : (1:ℝ)/2 ≤ a := by
  have t := Rat.cast_le (K:=ℝ) |>.mpr h
  push_cast at t
  exact t

theorem L_bound (r : ℚ) (n : ℕ) (a b : ℚ) (pr : 0 < r) (ha : 1/2 ≤ a)
    (hb : b < 1) (ab : a < b) (ra : 2 ≤ r*a) :
    (L r n a b : ℝ) ≤ ∫ w in (a:ℝ)..b, g r w := by
  have p : (0:ℝ) < r := by exact_mod_cast pr
  induction n generalizing a b with
  | zero =>
    have h := lower (a:=(a:ℝ)) (b:=(b:ℝ)) p (half ha)
      (by exact_mod_cast hb) (by exact_mod_cast ab) (by exact_mod_cast ra)
    have ta := (bounds (r*a-1) (by linarith)).1
    have tb := (bounds (r*b-1) (by nlinarith)).1
    simp only [L]
    push_cast at ta tb ⊢
    have h₀ : (1:ℝ)/2 ≤ a := half ha
    have h₁ : (a:ℝ) < b := by exact_mod_cast ab
    have h₂ : (b:ℝ) < 1 := by exact_mod_cast hb
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add ta tb) (by norm_num))
      (mul_nonneg (by linarith) (by linarith))) (by linarith)).trans h
  | succ n ih =>
    let m := (a+b)/2
    have am : a < m := by unfold m; linarith
    have mb : m < b := by unfold m; linarith
    have ma := ha.trans am.le
    have rm := ra.trans (mul_le_mul_of_nonneg_left am.le pr.le)
    have sum := add_le_add (ih a m ha (mb.trans hb) am ra) (ih m b ma hb mb rm)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (gi p (half ha) (by exact_mod_cast mb.trans hb) (by exact_mod_cast am.le)
        (by exact_mod_cast ra))
      (gi p (half ma) (by exact_mod_cast hb) (by exact_mod_cast mb.le)
        (by exact_mod_cast rm))] at sum
    rw [L,Rat.cast_add]
    exact sum
