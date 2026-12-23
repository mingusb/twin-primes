module
public import TriadSwap

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

theorem reflect_y {n : ℕ} {F S : Finset ℕ} {r : Z3} (hr : r ≠ 0)
    (pos : 0 < n) (zero : 0 ∈ F) (safe : SafePair (range (3*n)) F r)
    (sm : S ⊆ part (range (3*n)) r) (hs : S.Nonempty)
    (hX : part (range (3*n)) r ⊆ part F r ∪ sums S (part F 0))
    (hY : part (range (3*n)) 0 ⊆ part F 0 ∪ sums S (part F (-r)))
    (few : (part F 0).card < n) :
    2*n ≤ 2*(part F r).card + 1 + (part F 0).card + S.card*(part F (-r)).card +
      95*(part F 0).card := by
  let I := range (3*n)
  let X := part I r
  let Y := part I 0
  have miss : (Y \ part F 0).Nonempty :=
    sdiff_nonempty.mpr (fun sub => few.not_ge ((plenty n 0).trans (card_le_card sub)))
  let y := (Y \ part F 0).min' miss
  obtain ⟨ym,ny⟩ := mem_sdiff.mp (show y ∈ Y \ part F 0 from min'_mem _ _)
  have first (t : ℕ) (mt : t ∈ Y) (h : t < y) : t ∈ part F 0 := by
    by_contra he
    exact h.not_ge (min'_le _ _ (mem_sdiff.mpr ⟨mt,he⟩))
  have inside : ∀ x ∈ X, ∀ z ∈ S, z < x → x ≤ y → z+(y-x) ∈ Y := by
    intro x hx z hz l w
    have h := mem_range.mp (mem_part.mp ym).1
    refine mem_part.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_add, Nat.cast_sub w, (mem_part.mp (sm hz)).2, (mem_part.mp hx).2,
      (mem_part.mp ym).2, zero_sub, add_neg_cancel]
  have t := mirror hX hY hs inside first
  have v := two_anchors hr (mem_range.mpr (by omega)) zero safe ym ny
  change (clash X (part F r) (part F (-r)) y).card + Y.card ≤ _ at t
  have px := plenty n r
  have py := plenty n 0
  unfold X Y I at *
  omega

/-- A small table cannot cover both chosen residues. -/
theorem reject {n : ℕ} {F : Finset ℕ} {r : Z3} (hr : r ≠ 0)
    (zero : 0 ∈ F) (safe : SafePair (range (3*n)) F r)
    (total : (part F 0).card + (part F r).card + (part F (-r)).card = F.card)
    (small : 115345*F.card < 2403*n)
    (lo : n ≤ 48*F.card + (part F r).card) (asc : (part F r).card ≤ (part F (-r)).card) :
    False := by
  have pos : 0 < n := by omega
  let I := range (3*n)
  let J := part I 0 ∪ part I r
  obtain ⟨B,bs,hb,cover⟩ := greedy J F zero
  have cap := safe B bs hb
  have pair : (part B 0).card+(part B r).card ≤ 97 := by
    rw [← card_union_of_disjoint (apart hr.symm), ← pair_split bs]
    exact cap
  have zn : 0 ∈ J := mem_union_left _ (mem_part.mpr ⟨mem_range.mpr (by omega),Nat.cast_zero⟩)
  have zb : 0 ∈ part B 0 := by
    obtain ⟨⟨b,d⟩,m,e⟩ := mem_image.mp (cover zn)
    change b+d=0 at e
    have t : b=0 := by omega
    exact mem_part.mpr ⟨t ▸ (mem_product.mp m).1,Nat.cast_zero⟩
  have cy := split_cover bs 0 (subset_union_left.trans cover)
  have cx := split_cover bs r (subset_union_right.trans cover)
  rw [zero_sub] at cy
  rw [sub_self] at cx
  have d := (plenty n 0).trans (budget_sums cy)
  have f := (plenty n r).trans (budget_sums cx)
  obtain ⟨b,c,q⟩ := budget (by rw [total]; exact small) (by rw [total]; exact lo)
    asc pair (card_pos.mpr ⟨0,zb⟩) d f
  have eq : part B 0 = {0} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr zb) (by rw [b,card_singleton])
  rw [eq,sums_zero] at cy cx
  have sub : part B r ⊆ part I r := by
    intro i hi
    have k := (union_subset (part_le I 0) (part_le I r)) (bs (mem_part.mp hi).1)
    exact mem_part.mpr ⟨k,(mem_part.mp hi).2⟩
  have z := reflect_y hr pos zero safe sub (card_pos.mp c) cx cy (by omega)
  have w := Nat.mul_le_mul_right (part F (-r)).card q
  omega


end
end PrimeWindows.Gap.Extract.Modular.Triad
