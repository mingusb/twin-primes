module
public import DifferenceRows

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

def sums (A D : Finset ℕ) := (A ×ˢ D).image (fun y => y.1+y.2)

/-- Greedily adjoin the least uncovered element. The cover is directed
so only positive differences are counted. -/
theorem greedy (I D : Finset ℕ) (z : 0 ∈ D) :
    ∃ A ⊆ I, ¬ Meets (· ∈ D) A ∧ I ⊆ sums A D := by
  induction I using Finset.strongInductionOn
  case _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,Subset.rfl,by simp [Meets],empty_subset _⟩
    let m := I.min' h
    have hm : m ∈ I := min'_mem _ _
    let J := I.filter (fun n => n-m ∉ D)
    have proper : J ⊂ I :=
      ⟨filter_subset _ _,fun k => (mem_filter.mp (k hm)).2 (by simpa using z)⟩
    obtain ⟨A,b,avoid,c⟩ := ih J proper
    refine ⟨insert m A,insert_subset hm (b.trans proper.1),?_,?_⟩
    · rintro ⟨i,hi,j,hj,lt,f⟩
      have a : j ∈ A := (mem_insert.mp hj).resolve_left (fun e =>
        (min'_le I _ ((insert_subset hm (b.trans proper.1)) hi)).not_gt (lt.trans_eq e))
      rcases mem_insert.mp hi with rfl|k
      · exact (mem_filter.mp (b a)).2 f
      exact avoid ⟨i,k,j,a,lt,f⟩
    intro n v
    by_cases q : n-m ∈ D
    · exact mem_image.mpr ⟨(m,n-m),mem_product.mpr ⟨mem_insert_self ..,q⟩,
        Nat.add_sub_of_le (min'_le _ _ v)⟩
    obtain ⟨⟨i,d⟩,w,e⟩ := mem_image.mp (c (mem_filter.mpr ⟨v,q⟩))
    exact mem_image.mpr ⟨(i,d),mem_product.mpr ⟨mem_insert_of_mem (mem_product.mp w).1,
      (mem_product.mp w).2⟩,e⟩

theorem skipSeven : Wins 34 {3,5,11,13,17,19,23,29,31} 79 := by
  apply step (p:=3) (n:=53) (by decide) (by decide)
  rw [show ({3,5,11,13,17,19,23,29,31} : Finset ℕ).erase 3 = {5,11,13,17,19,23,29,31}
    by decide]
  exact Sites34.node2036

theorem restricted {E : ℕ → Prop} (a : Captures E) (S : Finset ℕ) (h : 79 ≤ S.card)
    (skip : misses S 7) : Meets (fun x => E (2*x)) S := by
  obtain ⟨H,sub,c,hp⟩ := skipSeven S h
  have ok : ∀ p : ℕ, p.Prime → p ∣ 2 ∨ misses H p := by
    intro p pr
    by_cases eq : p=7
    · subst p;exact Or.inr (skip.sub sub)
    by_cases b : p < 35
    · have f : ∀ q ∈ range 35, Nat.Prime q → q ≠ 7 →
          q ∣ 2 ∨ q ∈ ({3,5,11,13,17,19,23,29,31} : Finset ℕ) := by decide +kernel
      exact (f p (mem_range.mpr b) pr eq).imp_right (hp p)
    exact Or.inr (misses_large (by omega))
  have size : (H.image (fun x => 2*x+0)).card = 34 := by
    rw [card_image_of_injective _ (fun i j e => by omega),c]
  obtain ⟨x,hx,y,hy,l,r⟩ := a _ size (affine ok)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨i,sub hi,j,sub hj,by omega,by simpa only [Nat.mul_sub,add_zero] using r⟩
#print axioms greedy
#print axioms restricted

end
end PrimeWindows.Gap.Extract.Modular
