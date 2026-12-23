module
public import NextCover

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Next
variable {A B D S : Finset ℕ} {L N : ℕ}

/-- The mathematical contract of an output pattern. -/
def Fresh (G : Finset ℕ) (L : ℕ) (H : Finset ℕ) :=
  H ⊆ Icc 0 L ∧ H.card = 34 ∧ Admissible H ∧ ¬ Meets (· ∈ G) H

theorem thin (wide : S ⊆ range (7*N))
    (clear : ¬ Meets (· ∈ allowed (· ∈ D) L) S)
    (large : 91 ≤ S.card ∨ (79 ≤ S.card ∧ misses S 7)) (size : 14*N ≤ L+2) :
    ∃ H, Fresh D L H := by
  have pick : ∃ T ⊆ S, T.card = 34 ∧
      ∀ p : ℕ, p.Prime → p ∣ 2 ∨ misses T p := by
    rcases large with u|⟨v,w⟩
    · obtain ⟨T,t,k,m⟩ := Sites34.node2046 S u
      refine ⟨T,t,k,?_⟩
      intro p hp
      by_cases b : p < 35
      · have f : ∀ q ∈ range 35, Nat.Prime q →
            q ∣ 2 ∨ q ∈ ({3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide +kernel
        exact (f p (mem_range.mpr b) hp).imp_right (m p)
      exact Or.inr (misses_large (by omega))
    obtain ⟨T,t,k,m⟩ := skipSeven S v
    refine ⟨T,t,k,?_⟩
    intro p hp
    by_cases e : p=7
    · subst p; exact Or.inr (w.sub t)
    by_cases b : p < 35
    · have f : ∀ q ∈ range 35, Nat.Prime q → q ≠ 7 →
          q ∣ 2 ∨ q ∈ ({3,5,11,13,17,19,23,29,31} : Finset ℕ) := by decide +kernel
      exact (f p (mem_range.mpr b) hp e).imp_right (m p)
    exact Or.inr (misses_large (by omega))
  obtain ⟨T,t,k,m⟩ := pick
  refine ⟨T.image (fun i => 2*i+0),?_,?_,affine m,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have u := mem_range.mp (wide (t hy))
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [card_image_of_injective _ (fun i j e => by omega),k]
  intro z
  obtain ⟨x,hx,y,hy,l,r⟩ := z
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact avoiding size wide clear ⟨i,t hi,j,t hj,by omega,by simpa only [Nat.mul_sub,add_zero] using r⟩

theorem generate (n : 31200 < N) (size : 14*N ≤ L+2) (short : 600*(D.card+1) ≤ 47*N ∨ (N=71428 ∧ D.card < 5596)) :
    ∃ H, Fresh D L H := by
  let ZD := allowed (· ∈ D) L
  have zero : 0 ∈ ZD := mem_insert_self ..
  have lo : ZD.card ≤ D.card+1 := by
    apply (restrict (E:=(· ∈ D)) L).trans
    have gen (E : ℕ → Prop) (sub : ∀ a, E a → a ∈ D) : Tally E 0 L ≤ D.card :=
      card_le_card (fun i k => sub i (mem_filter.mp k).2)
    exact Nat.add_le_add_right (gen (· ∈ D) (fun _ h => h)) _
  let I := range (7*N)
  obtain ⟨A,kA,fA,cA⟩ := greedy I ZD zero
  obtain ⟨B,kB,fB,cB⟩ := greedy (I.filter fun i : ℕ => (i:Z) ≠ 0) ZD zero
  rcases three_exits zero n (by omega) cA cB with a|b|⟨ne,u,w⟩
  · exact thin kA fA (Or.inl a) size
  · have no : misses B 7 := by
      refine ⟨0,by decide,?_⟩
      intro i hi t
      exact (mem_filter.mp (kB hi)).2 (ZMod.val_injective 7 (by rw [ZMod.val_natCast,t,ZMod.val_zero]))
    exact thin (kB.trans (filter_subset ..)) fB (Or.inr ⟨b,no⟩) size
  obtain ⟨i,g,j,h,e,p⟩ := w
  obtain ⟨sub,k,f⟩ := extend kA fA cA ne u g h e p
  exact thin sub f (Or.inl k.ge) size

theorem million (D : Finset ℕ) (k : D.card < 5596) :
    ∃ H, Fresh D 1000000 H := generate (N:=71428) (by decide) (by decide) (by omega)



end Next

end
end PrimeWindows.Gap.Extract.Modular
