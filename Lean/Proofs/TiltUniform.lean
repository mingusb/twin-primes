module
public import TiltMass

@[expose] public section


/-! Uniformity in the cutoff. If the prime panel has bounded height,
then the exponent is so large that geometric decay alone suffices. -/
namespace GapTwo.Tilt
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem many : ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, Drift.scale X ≤ j →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ((primes X).card:ℝ) * r^j ≤ 1.001 * exp (r*Drift.scale X) * Sharp.size X := by
  filter_upwards [band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.001)),
    eventually_gt_atTop 1] with X s x
  intro j t r u v
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith
  have xl := Real.log_pos xp
  have q : r^j * log X ≤ exp (r*Drift.scale X) := by
    have g := Real.add_one_le_exp (r-1)
    have e := pow_le_pow_left₀ u (by linarith : r ≤ exp (r-1)) j
    refine (mul_le_mul_of_nonneg_right e xl.le).trans ?_
    rw [←Real.exp_nat_mul, ←Real.exp_log xl, ←Real.exp_add, Real.exp_le_exp]
    unfold Drift.scale at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr v)]
  have p : ((primes X).card:ℝ) ≤ 1.001 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  refine (mul_le_mul_of_nonneg_right p (pow_nonneg u _)).trans ?_
  rw [Sharp.size]
  field_simp
  linarith only [q]

theorem high {Z : ℝ} (h : 2 ≤ Z) : ∀ᶠ X : ℕ in atTop,
    ∀ m : ℝ, 4.001 ≤ m → m ≤ 2*(Drift.scale X+4) → Z ≤ height m X := by
  have lz := Real.log_pos (show 1 < Z by linarith)
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop (max 4 (8*log Z))),
    eventually_gt_atTop 1] with X a x
  obtain ⟨y,i⟩ := max_le_iff.mp a
  intro m d b
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith
  have xl := Real.log_pos xp
  have mp : 0 < m := by linarith
  have t := Real.sum_le_exp_of_nonneg (show 0 ≤ Drift.scale X by linarith) 3
  rw [show exp (Drift.scale X) = log X from Real.exp_log xl] at t
  norm_num [sum_range_succ,Nat.factorial] at t
  apply (Real.log_le_log_iff (by linarith : 0 < Z) (by unfold height Thin.cutoff; positivity)).mp
  rw [height,Thin.cutoff,Real.log_rpow px,one_div,inv_mul_eq_div,le_div_iff₀ mp]
  have f : m ≤ 4*Drift.scale X := by linarith
  nlinarith only [t,y,mul_le_mul_of_nonneg_right i (show 0 ≤ Drift.scale X by linarith),
    mul_le_mul_of_nonneg_left f lz.le]

theorem uniform : ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, ∀ m : ℝ, 4.001 ≤ m → m ≤ 2*(j+4:ℝ) →
    ∀ A ⊆ primes X, (∀ p ∈ A, (Tail.hit (sample m X) (p+2)).card ≤ j) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    (A.card:ℝ) * r^j ≤ 1.4 * m * exp (r*Drift.scale X) * Sharp.size X := by
  obtain ⟨Z,z,w⟩ := upper
  filter_upwards [w,high z,many] with X h c u
  intro j m d a A s e r p b
  by_cases v : Drift.scale X ≤ j ∨ r = 1
  · have f : ((primes X).card:ℝ) * r^j ≤ 1.001 * exp (r*Drift.scale X) * Sharp.size X := by
      rcases v with i|i
      · exact u _ i _ p b
      subst r
      obtain ⟨n,g⟩ := exists_nat_ge (Drift.scale X)
      simpa using u _ g 1 zero_le_one le_rfl
    refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card s)) (pow_nonneg p _)).trans f).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (exp_pos _).le) (by unfold Sharp.size; positivity)
  push Not at v
  have q := c m d (by linarith [v.1])
  rw [←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg s
    (fun _ _ _ => pow_nonneg p _)).trans (h m d q r p (lt_of_le_of_ne b v.2)))
  exact fun i l => pow_le_pow_of_le_one p (by linarith) (e i l)

#print axioms uniform
end
end GapTwo.Tilt
