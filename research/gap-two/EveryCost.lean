import EveryFactor

/-! The initial cost of including semiprimes is linear in r log log X.
All higher contributions are bounded using the original graded score. -/
namespace GapTwo.Every
open Strip Finset Filter Real
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem extra {r : ℝ} (a : 0 ≤ r) (X : ℕ) :
    Soft.score r X ≤ score r X + r*((Thin.exactCount X 2).card:ℝ) := by
  rw [Soft.score,score,Tail.total,Tail.total,Thin.exactCount,←sum_boole,
    Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  generalize cardFactors (p+2) = k at v ⊢
  rcases show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with h|h|h
  · subst k; norm_num [geometric,Soft.weight]
  · subst k; norm_num [geometric,Soft.weight]
  have t : (3:ℝ) ≤ k := by exact_mod_cast h
  rw [geometric, if_neg (show k ≠ 1 by omega), if_neg (show k ≠ 2 by omega),
    mul_zero,add_zero,Soft.weight,←neg_one_mul (r^(k-1))]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg a _)

theorem relation (r : ℝ) (X : ℕ) :
    linear r X = score r X + 2*(Soft.score r X - ((Soft.twins X).card:ℝ)) := by
  rw [affine_eq,geometric_eq,Soft.tilt]
  ring

theorem both : ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r * Drift.scale X < 1 →
    ((Soft.twins X).card:ℝ) - linear r X ≤
      (50*(r*Drift.scale X) + 3*Sharp.costCurve (r*Drift.scale X)) * Sharp.size X := by
  filter_upwards [Sharp.five, Sharp.all_scores] with X f g
  intro r a b
  have q : Thin.exactCount X 2 ⊆ Tail.few X 2 := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.le⟩
  have v := (Nat.cast_le.mpr (card_le_card q)).trans (f 2 (by omega))
  norm_num at v
  rw [relation]
  linarith only [extra a X,g r a b, mul_le_mul_of_nonneg_left v a]

def loss (F : ℝ → ℕ → ℝ) (r : ℕ → ℝ) (X : ℕ) :=
  Soft.normal X (((Soft.twins X).card:ℝ) - F (r X) X)

theorem negligible {r : ℕ → ℝ} (a : ∀ᶠ X : ℕ in atTop, 0 ≤ r X)
    (t : Tendsto (fun X => r X * Drift.scale X) atTop (𝓝 0)) :
    Tendsto (loss linear r) atTop (𝓝 0) ∧ Tendsto (loss score r) atTop (𝓝 0) := by
  have g := (t.const_mul 50).add ((Graded.curve.tendsto.comp t).const_mul 3)
  rw [show Sharp.costCurve 0 = 0 by norm_num [Sharp.costCurve]] at g
  norm_num at g
  have j (F : ℝ → ℕ → ℝ) (c : ∀ y : ℝ, 0 ≤ y → ∀ X : ℕ, linear y X ≤ F y X ∧
      F y X ≤ ((Soft.twins X).card:ℝ)) : Tendsto (loss F r) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ g
    · filter_upwards [a] with X u
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (c _ u X).2) (sq_nonneg _)) (Nat.cast_nonneg _)
    filter_upwards [a,both,t.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 1]
      with X u s v x
    have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
    have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((sub_le_sub_left (c _ u X).1 _).trans (s _ u v)) (sq_nonneg (log X))) p.le
    refine q.trans_eq ?_
    simp only [Sharp.size]
    field_simp
  exact ⟨j linear (fun y h X => ⟨le_rfl,(fine h X).1.trans (fine h X).2⟩),j score
    (fun y h X => ⟨(fine h X).1,(fine h X).2⟩)⟩

#print axioms both
#print axioms negligible
end
end GapTwo.Every
