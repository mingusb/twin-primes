import ResidueSwap

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

/-- Restrict the single set of candidate differences to even values.
Zero is included only for the cover. -/
def allowed (E : ℕ → Prop) (L : ℕ) :=
  insert 0 ((Ioc 0 (L/2)).filter fun i => E (2*i))

theorem restrict {E : ℕ → Prop} (L : ℕ) : (allowed E L).card ≤ Tally E 0 L + 1 := by
  let P := ((Ioc 0 (L/2)).filter fun i => E (2*i))
  have s : P.image (fun i => 2*i) ⊆ (Ioc 0 (0+L)).filter E := by
    intro v hv
    obtain ⟨i,w,rfl⟩ := mem_image.mp hv
    obtain ⟨g,f⟩ := mem_filter.mp w
    obtain ⟨m,n⟩ := mem_Ioc.mp g
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
  have k := card_le_card s
  rw [card_image_of_injective _ (fun i j h => by omega)] at k
  exact (card_insert_le ..).trans (Nat.add_le_add_right k 1)

theorem avoiding {E : ℕ → Prop} {N L : ℕ} (h : 14*N ≤ L+2) {S : Finset ℕ}
    (s : S ⊆ range (7*N)) (a : ¬ Meets (· ∈ allowed E L) S) :
    ¬ Meets (fun x => E (2*x)) S := by
  rintro ⟨i,hi,j,hj,g,u⟩
  have y := mem_range.mp (s hj)
  exact a ⟨i,hi,j,hj,g,mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,u⟩)⟩

theorem capped {E : ℕ → Prop} (a : Captures E) {A : Finset ℕ}
    (k : ¬ Meets (fun x => E (2*x)) A) (s : Z) :
    (A.filter fun i : ℕ => (i:Z) ≠ s).card ≤ 78 := by
  by_contra! n
  have m : misses (A.filter fun i : ℕ => (i:Z) ≠ s) 7 := by
    refine ⟨s.val,s.val_lt,fun i hi e => (mem_filter.mp hi).2 ?_⟩
    exact ZMod.val_injective 7 (by rw [ZMod.val_natCast,e])
  exact k ((restricted a _ n m).enlarge (filter_subset _ _))

theorem certificate {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    474*N ≤ 6084 * (Tally E 0 L + 1) := by
  let I := range (7*N)
  let J := I.filter fun i : ℕ => (i:Z) ≠ 0
  let D := allowed E L
  have zero : 0 ∈ D := mem_insert_self ..
  obtain ⟨A,kA,fA,cA⟩ := greedy I D zero
  obtain ⟨B,kB,fB,cB⟩ := greedy J D zero
  have u := avoiding h kA fA
  have v := avoiding h (kB.trans (filter_subset _ _)) fB
  have b : B.card ≤ 78 := by
    have g : B ⊆ B.filter fun i : ℕ => (i:Z) ≠ 0 :=
      fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (kB hi)).2⟩
    exact (card_le_card g).trans (capped a v 0)
  have k : A.card ≤ 90 := by
    by_contra! q
    exact u (Extract.even a _ q)
  have l (r : Z) : A.card ≤ 78 + mass A r := by
    have y := card_filter_add_card_filter_not (s:=A) (fun i : ℕ => (i:Z)=r)
    have q := capped a u r
    unfold mass
    rw [← y,add_comm]
    exact Nat.add_le_add_right q _
  have s (r : Z) : N ≤ ways A D r := lower fun _ m _ => cA m
  have t (r : Z) (g : r ≠ 0) : N ≤ ways B D r := lower fun _ m e =>
    cB (mem_filter.mpr ⟨m,e.symm ▸ g⟩)
  exact (joint k b l s t).trans (Nat.mul_le_mul_left _ (restrict L))

theorem million {E : ℕ → Prop} (a : Captures E) : 5564 ≤ Tally E 0 1000000 := by
  have h := certificate a (N:=71428) (L:=1000000) (by decide)
  omega

#print axioms certificate
#print axioms million

end
end PrimeWindows.Gap.Extract.Modular
