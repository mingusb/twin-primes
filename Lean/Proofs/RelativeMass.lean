module
public import MarginTest

@[expose] public section


/-! Keep the Euler product throughout both sides of the comparison. -/
namespace GapTwo.Ford
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
open MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable section

theorem relative_coefficient : Thin.C * Barrier.K ≤ 1.0061 * (2*c₂) := by
  have v : exp (-eulerMascheroniConstant) ≤ 0.61 := by
    have f : exp (-eulerMascheroniConstant)^2 ≤ (exp 1)⁻¹ := by
      rw [sq,←Real.exp_add,←Real.exp_neg,Real.exp_le_exp]
      linarith only [Real.one_half_lt_eulerMascheroniConstant]
    have w := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.7182818283)
      Real.exp_one_gt_d9.le
    rw [one_div,one_div] at w
    nlinarith only [f,w]
  have b := mul_le_mul_of_nonneg_left v positive_c₂.le
  rw [Thin.C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3),Barrier.K]
  have u : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [b,positive_c₂,congrArg (fun x : ℝ => c₂*x) u]

theorem relative_price : ∀ᶠ X : ℕ in atTop, Thin.C * Barrier.V (big X) * (primes X).card ≤
    4.026 * forecast X := by
  have cp := Thin.kpos
  have c := Thin.Cpos
  have t := (Barrier.W_limit.comp grow).eventually
    (gt_mem_nhds (show Barrier.K < 1.00001 * Barrier.K by linarith))
  filter_upwards [t,band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.00001)),
    eventually_gt_atTop 1] with X v s x
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith
  have xl := Real.log_pos xp
  have cc := positive_c₂
  change Barrier.W (z X) * log ((X:ℝ)^(1/4.001:ℝ)) < 1.00001*Barrier.K at v
  rw [Real.log_rpow px,one_div,inv_mul_eq_div,←mul_div_assoc,div_lt_iff₀ (by norm_num)] at v
  have h : Thin.C * Barrier.V (big X) ≤ 4.0258 * (2*c₂) / log X := by
    rw [le_div_iff₀ xl]
    change Thin.C * Barrier.W (z X) * log X ≤ 4.0258 * (2*c₂)
    linarith only [mul_lt_mul_of_pos_left v c,relative_coefficient,cc]
  have p : ((primes X).card:ℝ) ≤ 1.00001 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  refine (mul_le_mul h p (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [forecast]
  field_simp
  norm_num

theorem relative_line : ∀ᶠ X : ℕ in atTop, ∀ S ⊆ big X,
    ((cell (big X) S X).card:ℝ) ≤ 4.026*forecast X * cost S + err X (D X) (big X) S := by
  obtain ⟨z₀,w⟩ := Switch.estimate
  filter_upwards [relative_price,grow.eventually (eventually_ge_atTop z₀),
    grow.eventually (eventually_ge_atTop 2)] with X g t b
  have h : Tail.Good (big X) := Thin.panel_good _ _
  have f : z X < (D X:ℝ) := by
    refine lt_of_le_of_lt (show z X ≤ (z X)^2 by nlinarith) ?_
    unfold D Thin.level
    push_cast
    exact Nat.lt_floor_add_one _
  have d : 1 < D X := by exact_mod_cast (show (1:ℝ) < D X by linarith)
  have u : ∀ q ∈ big X, q < D X := fun q v => Nat.cast_lt.mp
    (((Barrier.head_iff (by linarith : 0 ≤ z X)).mp v).2.1.trans_lt f)
  intro S l
  have p : 0 ≤ cost S := by
    apply prod_nonneg
    intro q m
    have r : (3:ℝ) ≤ q := by exact_mod_cast (h _ (l m)).1
    exact one_div_nonneg.mpr (by linarith)
  exact (major h l d u (w (z X) t b _ sdiff_subset)).trans
    (add_le_add (mul_le_mul_of_nonneg_right g p) le_rfl)

theorem relative_bulk (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * bulk j X ≤ 4.032 * forecast X * Drift.scale X ^ j := by
  filter_upwards [relative_line,charge j,mass j,eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop 1)] with X h b p x l
  have u : small j X ⊆ big X := nest x.le (by norm_num) (by
    unfold divisor;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have e := sum_le_sum (s:=subsets j X) (fun S m => h S ((mem_powersetCard.mp m).1.trans u))
  have a := (Moving.positive x).le
  rw [sum_add_distrib,←Finset.mul_sum] at e
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) j.factorial)).trans ?_
  have r := mul_le_mul_of_nonneg_left p a
  have y := mul_le_mul_of_nonneg_left (one_le_pow₀ l (n:=j)) a
  linarith only [r,b,y,a]

#print axioms relative_bulk
end
end GapTwo.Ford
