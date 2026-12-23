import TiltCount

namespace GapTwo.Tilt
open Strip Filter Finset Real Classical
noncomputable section

/-! The rate minimizes the displayed one-parameter bound, including
the limiting case j = 0. It need not maximize a signed score. -/
theorem stationary {r t : ℝ} (a : 0 ≤ r) (p : 0 < t) (j : ℕ) :
    r^j ≤ t^j * exp ((j:ℝ)*(r/t - 1)) := by
  have z : r ≤ t * exp (r/t - 1) := (div_le_iff₀' p).mp (by
    linarith only [Real.add_one_le_exp (r/t - 1)])
  rw [Real.exp_nat_mul,←mul_pow]
  exact pow_le_pow_left₀ a z j

theorem optimal {X : ℕ} (l : 0 < Drift.scale X) (j : ℕ)
    {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) :
    exp (rate j X * Drift.scale X) * r^j ≤ exp (r*Drift.scale X) * (rate j X)^j := by
  by_cases z : j = 0
  · subst j
    simp only [rate,Nat.cast_zero,zero_div,min_eq_right zero_le_one,
      zero_mul,exp_zero,pow_zero,mul_one]
    exact Real.one_le_exp (mul_nonneg a l.le)
  have p : 0 < rate j X := by unfold rate;positivity
  refine (mul_le_mul_of_nonneg_left (stationary a p j) (exp_pos _).le).trans ?_
  rw [mul_left_comm,←Real.exp_add,mul_comm (exp (r*Drift.scale X))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.le _)
  rw [Real.exp_le_exp]
  rcases le_total (Drift.scale X) (j:ℝ) with u|u
  · rw [rate,min_eq_left ((le_div_iff₀ l).mpr (by simpa using u)),div_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr b)]
  have t : 0 < (j:ℝ) := by positivity
  rw [rate,min_eq_right ((div_le_iff₀ l).mpr (by simpa using u))]
  exact le_of_eq (by field_simp;ring)

theorem six : ∀ᶠ X : ℕ in atTop,
    ((Tail.few X 6).card:ℝ) ≤ 0.399 * Sharp.size X * (Drift.scale X)^5 := by
  filter_upwards [all,Drift.scale_limit.eventually (eventually_ge_atTop 5)] with X f l
  refine (f 5).trans ?_
  have s : 0 ≤ Sharp.size X := by unfold Sharp.size;positivity
  have w := below (j:=5) (by decide) (X:=X) (by norm_num;exact l)
  rw [limitCount,w]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) s).trans ?_
  have t : 1.4 * span 5 * (exp 1 / 5)^5 ≤ 0.399 := by
    have v := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 5
    rw [div_pow]
    have e : span 5 = 6 := by norm_num [span]
    rw [e]
    linarith only [v]
  have v : 0 ≤ Drift.scale X := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t s) (pow_nonneg v _))
  push_cast
  ring

#print axioms optimal
#print axioms six
end
end GapTwo.Tilt
