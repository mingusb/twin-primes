module
public import ChenRecursion

@[expose] public section


namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- A comparison replaces only the factor-count labels of actual prime
starts. No modified label is asserted to come from a factorization. -/
structure Layout (S : Finset ℕ) (n : ℕ) (N pos base tag : ℕ → ℕ) (R : Finset ℕ) : Prop where
  subset : R ⊆ S
  size : (∑ i ∈ range n, N i) + R.card = S.card
  keep : ∀ p ∈ R, tag p = base p
  labels : ∀ p ∈ S, tag p = base p ∨ ∃ i ∈ range n, tag p = pos i
  formula : ∀ f : ℕ → ℝ, ∑ p ∈ S, f (tag p) =
    (∑ i ∈ range n, (N i:ℝ) * f (pos i)) + ∑ p ∈ R, f (base p)

theorem allocate (S : Finset ℕ) (n : ℕ) (N pos base : ℕ → ℕ)
    (fit : ∑ i ∈ range n, N i ≤ S.card) :
    ∃ tag R, Layout S n N pos base tag R := by
  induction n generalizing S with
  | zero =>
    exact ⟨base,S,Subset.rfl,by simp,fun _ _ => rfl,fun _ _ => Or.inl rfl,by simp⟩
  | succ n ih =>
    rw [sum_range_succ] at fit
    obtain ⟨U,hU,e⟩ := exists_subset_card_eq (by omega : N n ≤ S.card)
    have sz : (S \ U).card = S.card - N n := by rw [card_sdiff_of_subset hU,e]
    obtain ⟨t,R,b⟩ := ih (S \ U) (by omega)
    let tag (p : ℕ) := if p ∈ U then pos n else t p
    have hh : ∀ p ∈ S \ U, tag p = t p := fun p u => if_neg (mem_sdiff.mp u).2
    refine ⟨tag,R,b.subset.trans sdiff_subset,?_,?_,?_,?_⟩
    · rw [sum_range_succ]
      have z := b.size
      omega
    · intro p u
      rw [hh p (b.subset u),b.keep p u]
    · intro p u
      by_cases a : p ∈ U
      · exact Or.inr ⟨n,mem_range.mpr (by omega),if_pos a⟩
      have v := mem_sdiff.mpr ⟨u,a⟩
      rw [hh p v]
      exact (b.labels p v).imp_right (fun ⟨i,m,w⟩ => ⟨i,mem_range.mpr (by
          have := mem_range.mp m
          omega),w⟩)
    · intro f
      rw [←sum_sdiff hU,sum_range_succ,sum_congr rfl
        (fun p u => congrArg f (hh p u)),b.formula]
      have c : ∑ p ∈ U, f (tag p) = (N n:ℝ)*f (pos n) := by
        rw [sum_congr rfl (fun p u => congrArg f (show tag p = pos n from if_pos u)),
          sum_const,e,nsmul_eq_mul]
      rw [c]
      ring


end
end GapTwo.Profile
