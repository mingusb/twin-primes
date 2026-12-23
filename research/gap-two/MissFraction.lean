import MissScore

/-! A fixed discount fails, including the particular ratio 1/4 tested
in the census. An adaptive discount is covered by SoftLimit instead. -/
namespace GapTwo.Miss
open Strip Finset Filter Real Classical
noncomputable section

theorem consecutive {f : ℕ → ℝ} (j : ℕ) (a : f 1 ≤ 1) (b : ∀ k ≥ 2, f k ≤ 0)
    (e : ∀ k, j+2 ≤ k → k ≤ j+5 → f k < 0) :
    ∀ᶠ X : ℕ in atTop, Tail.total f X < 0 := by
  let m := min (min (-f (j+2)) (-f (j+3))) (min (-f (j+4)) (-f (j+5)))
  have t : 0 < m := by
    unfold m
    simp only [lt_min_iff,neg_pos]
    exact ⟨⟨e _ (by omega) (by omega),e _ (by omega) (by omega)⟩,
      e _ (by omega) (by omega),e _ (by omega) (by omega)⟩
  apply failure j a b t
  intro k h l
  rw [le_neg]
  unfold m
  rcases (show k = j+2 ∨ k = j+3 ∨ k = j+4 ∨ k = j+5 by omega)
    with rfl|rfl|rfl|rfl <;> simp

theorem fractional {r : ℝ} (h : 0 < r) :
    ∀ᶠ X : ℕ in atTop, Soft.score r X < 0 := by
  apply consecutive (f:=Soft.weight r) 1
  · norm_num [Soft.weight]
  · intro k u
    have v : (2:ℝ) ≤ k := by exact_mod_cast u
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) (pow_nonneg h.le _)
  intro k u _
  have v : (2:ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  exact mul_neg_of_neg_of_pos (sub_neg.mpr v) (pow_pos h _)

theorem fractional_loss_blocks (w : ℕ) (hw : 0 < w) {r : ℝ} (h : 0 < r) :
    ∀ cutoff : ℕ, ∃ i ≥ cutoff, Tail.block (Soft.weight r) (i*w) ((i+1)*w) < 0 := by
  obtain ⟨t,u⟩ := eventually_atTop.mp (fractional h)
  intro cutoff
  let n := max t cutoff
  have m : n ≤ n*w := Nat.le_mul_of_pos_right _ hw
  have s := u (n*w) (le_trans (le_max_left _ _) m)
  rw [Soft.score,←Tail.block_total,two_mul] at s
  obtain ⟨i,_,a⟩ := Tail.negative_piece _ w _ n s
  refine ⟨n+i, le_trans (le_max_right _ _) (by omega : n ≤ n+i), ?_⟩
  rw [add_assoc n i 1,add_mul n i w,add_mul n (i+1) w]
  exact a

theorem sample_rule_fails :
    ∀ cutoff : ℕ, ∃ i ≥ cutoff,
      Tail.block (Soft.weight (1/4)) (i*25000000) ((i+1)*25000000) < 0 :=
  fractional_loss_blocks _ (by decide) (by norm_num)

#print axioms consecutive
#print axioms fractional
#print axioms sample_rule_fails
end
end GapTwo.Miss
