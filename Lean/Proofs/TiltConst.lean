module
public import TiltLevel
public import TiltLocal

@[expose] public section


namespace GapTwo.Tilt
open Strip Strip.Survivor Filter Finset Real Classical
open MathlibNt.SieveTheory.SingularSeries MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable section

theorem twin : c₂ ≤ 0.684 := by
  rw [←same_constant]
  refine (liuUniversalProduct_le_truncated 7).trans ?_
  norm_num [liuUniversalProductTruncated,Finset.prod_range_succ,liuBaseDeviation,
    Nat.prime_two,Nat.prime_three,show Nat.Prime 5 by decide,show Nat.Prime 7 by decide,
    show ¬ Nat.Prime 4 by decide,show ¬ Nat.Prime 6 by decide]

theorem coeff : Thin.C * Barrier.K ≤ 1.382 := by
  have e : exp (-eulerMascheroniConstant) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [Real.one_half_lt_eulerMascheroniConstant])
  have b := mul_le_mul_of_nonneg_left e positive_c₂.le
  rw [Thin.C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3),Barrier.K]
  have u : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [twin,b,congrArg (fun x : ℝ => c₂*x) u]

theorem ceiling : Thin.C * exp 1 ≤ 5.5 := by
  have p : exp eulerMascheroniConstant < 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp
      (by linarith only [Real.eulerMascheroniConstant_lt_two_thirds,Real.log_two_gt_d9])
  have u : Thin.C ≤ 2.01 := by
    rw [Thin.C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3)]
    linarith only [p]
  exact (mul_le_mul u Real.exp_one_lt_d9.le (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem price {z r m : ℝ} {X : ℕ} (a : 0 ≤ z) (p : 0 ≤ r) (b : r ≤ 1)
    (x : 1 < (X:ℝ)) (h : 4 ≤ m)
    (w : Barrier.W z * log X ≤ 1.001*Barrier.K*m) :
    Thin.C * Thin.density (Barrier.head z) r * log X ≤ 1.39 * m * exp (r*Drift.scale X) := by
  have c := Thin.Cpos
  have f : Barrier.W z * log X ≤ 1.39 * m / Thin.C := by
    rw [le_div_iff₀ c]
    linarith only [mul_le_mul_of_nonneg_right w c.le, mul_le_mul_of_nonneg_right coeff
      (show 0 ≤ m by linarith),h]
  have g := cost a p b x f ((le_div_iff₀ c).mpr (by linarith only [ceiling,h]))
  rw [mul_assoc,←le_div_iff₀' c,←div_mul_eq_mul_div]
  exact g

#print axioms price
end
end GapTwo.Tilt
