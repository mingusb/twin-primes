import ResidueAnchor

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
theorem shifted_certificate {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    2809*N ≤ 36054 * (Tally E 0 L + 1) := by
  by_cases hn : N = 0
  · simp [hn]
  let I := range (7*N)
  let D := allowed E L
  have zero : 0 ∈ D := mem_insert_self ..
  obtain ⟨A,kA,fA,cA⟩ := greedy I D zero
  have u := avoiding h kA fA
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
  apply (Modular.compare k l s ?_).trans (Nat.mul_le_mul_left _ (restrict L))
  intro j hj
  let J := I.filter fun i : ℕ => (i:Z) ≠ j
  obtain ⟨B,kB,fB,cB⟩ := greedy J D zero
  have v := avoiding h (kB.trans (filter_subset _ _)) fB
  have b : B.card ≤ 78 := by
    have g : B ⊆ B.filter fun i : ℕ => (i:Z) ≠ j :=
      fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (kB hi)).2⟩
    exact (card_le_card g).trans (capped a v j)
  have t (r : Z) (g : r ≠ j) : N ≤ ways B D r := lower fun _ m e =>
    cB (mem_filter.mpr ⟨m,e.symm ▸ g⟩)
  have z : 0 ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using Ne.symm hj⟩
  obtain ⟨⟨m,d⟩,ha,e⟩ := mem_image.mp (cB z)
  have a0 : m+d=0 := e
  have b0 := (mem_product.mp ha).1
  change m ∈ B at b0
  rw [show m=0 by omega] at b0
  exact ⟨B,b,b0,t⟩

theorem million_shifted {E : ℕ → Prop} (a : Captures E) : 5565 ≤ Tally E 0 1000000 := by
  have h := shifted_certificate a (N:=71428) (L:=1000000) (by decide)
  omega

#print axioms million_shifted

end
end PrimeWindows.Gap.Extract.Modular
