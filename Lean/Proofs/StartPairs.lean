module
public import GapFrequentRows
public import RootScores

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


variable {H : Finset ℕ} {D R x : ℕ}
theorem exact_pairs (size : H.card=34) : (pairs H).card = 561 := by
  let top := pairs H
  let bot := top.image Prod.swap
  have inj : Set.InjOn Prod.swap (top : Set (ℕ × ℕ)) :=
    fun _ _ _ _ e => by simpa using congrArg Prod.swap e
  have eq : bot.card = top.card := card_image_of_injOn inj
  have u : top ∪ bot = H.offDiag := by
    ext ⟨i,j⟩
    rw [mem_union,mem_offDiag]
    constructor
    · rintro (a|b)
      · obtain ⟨m,l⟩ := mem_filter.mp a
        exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,ne_of_lt l⟩
      · obtain ⟨⟨j,i⟩,q,e⟩ := mem_image.mp b
        cases e
        obtain ⟨m,l⟩ := mem_filter.mp q
        exact ⟨(mem_product.mp m).2,(mem_product.mp m).1,ne_of_gt l⟩
    · rintro ⟨a,b,h⟩
      rcases lt_or_gt_of_ne h with k|k
      · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,k⟩)
      · exact Or.inr (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,k⟩,rfl⟩)
  have d : Disjoint top bot := by
    rw [disjoint_left]
    intro v h k
    obtain ⟨a,m,rfl⟩ := mem_image.mp k
    exact (mem_filter.mp h).2.not_ge (mem_filter.mp m).2.le
  have a := card_union_of_disjoint d
  rw [u,offDiag_card,size,eq] at a
  change top.card=561
  omega

theorem best_pair {T : Finset ℕ} {b : ℝ} (size : H.card = 34)
    (small : ∀ a ∈ H, a ≤ D)
    (sel : ∀ n ∈ T, x < n ∧ n+D ≤ 2*x ∧ 2+R < n ∧
      1 < (hits H n).card ∧ Quiet H D R n)
    (rate : AtRate b x T.card) :
    ∃ w ∈ pairs H, AtRate (b/561) x (before (w.2-w.1) x R).card := by
  let f := fun w : ℕ × ℕ => (before (w.2-w.1) x R).card
  have k := counting small sel
  obtain ⟨w,m,maxi⟩ := exists_max_image (pairs H) f
    (card_pos.mp (by rw [exact_pairs size]; decide))
  have u : T.card ≤ 561 * f w := by
    have t := sum_le_sum maxi
    rw [sum_const,smul_eq_mul,exact_pairs size] at t
    exact k.trans t
  have v := rate.mono u
  refine ⟨w,m,?_⟩
  change AtRate (b/561) x (f w)
  unfold AtRate at v ⊢
  push_cast at v
  linarith only [v]

#print axioms best_pair

end
end PrimeWindows.Gap.Frequency
