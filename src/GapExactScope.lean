import GapJointScore

/-! Compare exactly what must be added when widening the cutoff.
A saving needs a sharper upper estimate, not just a larger list. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem more_here (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) {b : ℕ} (even : b%2 = 0) (D : ℕ) (le : b ≤ D) :
    ∃ k, ∀ x ≥ k, (seen m x b).card + (D-b)/156 ≤ (seen m x D).card := by
  have aux (i : ℕ) : ∃ k, ∀ x ≥ k,
      (seen m x b).card+i ≤ (seen m x (b+156*i)).card := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨d,hd⟩ := see_next src no pos (by omega : (b+156*i)%2 = 0)
      refine ⟨max a d,fun x hx => ?_⟩
      have e := ha x (by omega)
      have j := hd x (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc b]
      omega
  obtain ⟨k,h⟩ := aux ((D-b)/156)
  exact ⟨k,fun x hx => (h x hx).trans (card_le_card (seen_mono _ _ (by omega)))⟩

theorem wider_cost {x b D m : ℕ} (pos : 0 < m) (le : b ≤ D) :
    (seen m x D).card - (seen m x b).card ≤ (near D x).card - (near b x).card := by
  have mon : near b x ⊆ near D x := by
    intro n h
    obtain ⟨a,p,q,i,j,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,p,q,i,by omega,v⟩
  have sizes : seen m x D \ seen m x b ⊆ (events x (Ioc b D)).image Prod.snd := by
    intro d hd
    obtain ⟨h,no⟩ := mem_sdiff.mp hd
    obtain ⟨r,n,w,g⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp r
    have lt : b < d := by
      by_contra! h
      exact no (mem_filter.mpr ⟨mem_Icc.mpr ⟨l,h⟩,n,w,g⟩)
    have a := w.1
    have j := (Nat.le_mul_of_pos_left _ pos).trans_lt w.2
    have nb : n ∈ band x := mem_Ioc.mpr ⟨a,by omega⟩
    exact mem_image.mpr ⟨(n,d),mem_filter.mpr
      ⟨mem_product.mpr ⟨nb,mem_Ioc.mpr ⟨lt,u⟩⟩,g⟩,rfl⟩
  have sub : (events x (Ioc b D)).image Prod.fst ⊆ near D x \ near b x := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨a,r,g⟩ := facts hz
    obtain ⟨l,u⟩ := mem_Ioc.mp r
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,g.1,_,g.2.2.1,Nat.add_le_add_left u _,g.2.1⟩,?_⟩
    intro e
    obtain ⟨_,_,q,i,j,v⟩ := mem_filter.mp e
    exact g.2.2.2 q i (by omega) v
  have count := card_le_card sub
  rw [card_image_of_injOn unique,card_sdiff_of_subset mon] at count
  have m := (card_le_card sizes).trans card_image_le
  rw [card_sdiff_of_subset (seen_mono _ _ le)] at m
  exact m.trans count

theorem exact_increment (src : LocalScores) (no : ¬RecursWithin 154)
    {b : ℕ} (even : b%2 = 0) (D : ℕ) (le : b ≤ D) :
    ∃ k, ∀ x ≥ k, (near b x).card + (D-b)/156 ≤ (near D x).card := by
  obtain ⟨k,hk⟩ := more_here src no (by decide : 0 < 1) even D le
  refine ⟨k,fun x hx => ?_⟩
  have h := hk x hx
  have c := wider_cost (x := x) (by decide : 0 < 1) le
  have mon : near b x ⊆ near D x := by
    intro n hn
    obtain ⟨a,p,q,i,j,v⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨a,p,q,i,by omega,v⟩
  have q := card_le_card mon
  omega

#print axioms more_here
#print axioms wider_cost
#print axioms exact_increment


end
end PrimeWindows.Gap.Progression
