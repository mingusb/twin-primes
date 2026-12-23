module
public import TriadLower
public import SevenLedger

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
namespace Triad
open Cyclic
theorem restricted {E : ℕ → Prop} (a : Counts.MeetsAll 50 E) (S : Finset ℕ) (h : 98 ≤ S.card)
    (skip : misses S 3) : Meets (fun x => E (2*x)) S := by
  obtain ⟨H,sub,c,hp⟩ := Weighted50.state32764 S h
  have ok : ∀ p : ℕ, p.Prime → p ∣ 2 ∨ misses H p := by
    intro p pr
    by_cases eq : p=3
    · subst p;exact Or.inr (skip.sub sub)
    by_cases b : p < 51
    · have f : ∀ q ∈ range 51, Nat.Prime q → q ≠ 3 →
          q ∣ 2 ∨ q ∈ ({5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) := by decide +kernel
      exact (f p (mem_range.mpr b) pr eq).imp_right (hp p)
    exact Or.inr (misses_large (by omega))
  have size : (H.image (fun x => 2*x+0)).card = 50 := by
    rw [card_image_of_injective _ (fun i j e => by omega),c]
  obtain ⟨x,hx,y,hy,l,r⟩ := a _ size (affine ok)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨i,sub hi,j,sub hj,by omega,by simpa only [Nat.mul_sub,add_zero] using r⟩
theorem avoiding {E : ℕ → Prop} {N L : ℕ} (h : 6*N ≤ L+2) {S : Finset ℕ}
    (s : S ⊆ range (3*N)) (a : ¬ Meets (· ∈ Modular.allowed E L) S) :
    ¬ Meets (fun x => E (2*x)) S := by
  rintro ⟨i,hi,j,hj,g,u⟩
  have y := mem_range.mp (s hj)
  exact a ⟨i,hi,j,hj,g,mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,u⟩)⟩

theorem capped {E : ℕ → Prop} (a : Counts.MeetsAll 50 E) {A : Finset ℕ}
    (k : ¬ Meets (fun x => E (2*x)) A) (s : Z3) :
    (A.filter fun i : ℕ => (i:Z3) ≠ s).card ≤ 97 := by
  by_contra! n
  have m : misses (A.filter fun i : ℕ => (i:Z3) ≠ s) 3 := by
    refine ⟨s.val,s.val_lt,fun i hi e => (mem_filter.mp hi).2 ?_⟩
    exact ZMod.val_injective 3 (by rw [ZMod.val_natCast,e])
  exact k ((restricted a _ n m).enlarge (filter_subset _ _))

theorem certificate {E : ℕ → Prop} (a : Counts.MeetsAll 50 E) {N L : ℕ} (h : 6*N ≤ L+2) :
    99*N ≤ 4753 * (Tally E 0 L + 1) := by
  let I := range (3*N)
  let J := I.filter fun i : ℕ => (i:Z3) ≠ 0
  let D := Modular.allowed E L
  have zero : 0 ∈ D := mem_insert_self ..
  obtain ⟨A,kA,fA,cA⟩ := greedy I D zero
  obtain ⟨B,kB,fB,cB⟩ := greedy J D zero
  have u := avoiding h kA fA
  have v := avoiding h (kB.trans (filter_subset _ _)) fB
  have b : B.card ≤ 97 := by
    have g : B ⊆ B.filter fun i : ℕ => (i:Z3) ≠ 0 :=
      fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (kB hi)).2⟩
    exact (card_le_card g).trans (capped a v 0)
  have k : A.card ≤ 145 := by
    by_contra! q
    exact u ((Counts.scales a).2.1 _ q)
  have l (r : Z3) : A.card ≤ 97 + Cyclic.mass A r := by
    have y := card_filter_add_card_filter_not (s:=A) (fun i : ℕ => (i:Z3)=r)
    have q := capped a u r
    unfold Cyclic.mass
    rw [← y,add_comm]
    exact Nat.add_le_add_right q _
  have s (r : Z3) : N ≤ Cyclic.ways A D r := Cyclic.lower fun _ m _ => cA m
  have t (r : Z3) (g : r ≠ 0) : N ≤ Cyclic.ways B D r := Cyclic.lower fun _ m e =>
    cB (mem_filter.mpr ⟨m,e.symm ▸ g⟩)
  exact (both k b l s t).trans (Nat.mul_le_mul_left _ (Modular.restrict L))

theorem million {E : ℕ → Prop} (a : Counts.MeetsAll 50 E) : 3471 ≤ Tally E 0 1000000 := by
  have h := certificate a (N:=166667) (L:=1000000) (by decide)
  omega

theorem ford (h : Counts.Linear 50) : 3471 ≤ Tally After 0 1000000 :=
  million (Counts.fixed h)

#print axioms certificate
#print axioms ford

end Triad
end
end PrimeWindows.Gap.Extract.Modular
