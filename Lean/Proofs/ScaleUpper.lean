module
public import TwinUpper

@[expose] public section


namespace TwinUpper
open ShiftTest (T)
open ShiftTest.Facts.Sieve
noncomputable section

theorem quantitative {j : ℕ} (large : 201 ≤ j) :
    (j+1)^2 * T (2^j) ≤ 576*2^j := by
  let m := (j-1)/5
  have lb : 40 ≤ m := by unfold m; omega
  have le : m ≤ j := by unfold m; omega
  have ub : 5*m ≤ j-1 := by unfold m; omega
  have size : 2^j = 2*2^(j-1) := by
    conv_lhs => rw [show j = j-1+1 from by omega, pow_succ']
  have e : 2 ≤ 2^j := by have := Nat.two_pow_pos (j-1); omega
  have bound := simple e (by omega) (hu:=show 1 ≤ 2^m from Nat.two_pow_pos _)
    (Nat.pow_le_pow_right (by decide) le)
  have upper : (↑(2^j/2:ℕ):ℝ) + error (2^m) ≤ ↑(2^j:ℕ) := by
    apply (add_le_add_right ((cost lb).trans (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) ub)) _).trans
    exact_mod_cast (show 2^j/2 + 2^(j-1) ≤ 2^j by omega)
  have h := (harmonic_bounds m).1.trans (odds_lower (2^m))
  have a : (↑(j+1:ℕ):ℝ) ≤ 24*harmonic (nodes (2^m) 2) := by
    have k : (j:ℝ)+1 ≤ 6*m := by exact_mod_cast (show j+1 ≤ 6*m by unfold m; omega)
    rw [odds_eq (Or.inl rfl)]
    push_cast
    linarith only [k,h]
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2)
    (by positivity : (0:ℝ) ≤ T (2^j))
  rw [mul_pow] at p
  have ans : ((↑(j+1:ℕ):ℝ))^2 * (T (2^j):ℝ) ≤ 576 * ↑(2^j:ℕ) := by
    linarith only [p,bound.trans upper]
  exact_mod_cast ans

#print axioms quantitative
end
end TwinUpper
