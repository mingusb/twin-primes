module
public import LockAdjacent

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last
/-- Numerical part of the cover argument. It only needs the terminal
pair condition for the two finite covers supplied to it. -/
theorem marked {N G : ℕ} {A B D : Finset ℕ} (zero : 0 ∈ D)
    (dec : D.card ≤ G+1) (k : A.card ≤ 90) (b : B.card ≤ 78)
    (s : ∀ r, N ≤ ways A D r) (t : ∀ r, r ≠ 0 → N ≤ ways B D r)
    (last : ∀ ne : A.Nonempty, A.card = 90 →
      let C := range (7*N) \ sums (A.erase (A.max' ne)) D
      ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D) :
    (244*N ≤ 3120*(G + 1) + 78 ∧
      47*N < 600*(G + 1)+24 ∧
      (31200 < N → 47*N < 600*(G + 1))) ∧
      (N = 71428 → 5596 ≤ G) := by
  have old := accounting zero dec k b s t last
  refine ⟨old,?_⟩
  rintro rfl
  by_contra! six
  have pos := card_pos.mpr (show D.Nonempty from ⟨0,zero⟩)
  have few : D.card = 5596 := by
    have e := (accounting (G:=D.card-1) zero (by omega) k b s t last).2.2 (by decide)
    omega
  have small : 1092 * D.card < 86*71428 := by omega
  have full : A.card = 90 := by
    have w := (Nat.add_le_add_left (s 0) (6*71428)).trans (height s 0)
    by_contra! e
    have g := w.trans (Nat.mul_le_mul_right D.card (show A.card ≤ 89 by omega))
    omega
  have ne : A.Nonempty := card_pos.mp (by omega)
  let P := A.erase (A.max' ne)
  let C := range (7*71428) \ sums P D
  have u : P.card=89 := by
    unfold P
    rw [card_erase_of_mem (max'_mem _ _),full]
  have r : P ⊆ A := erase_subset ..
  have p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D := last ne full
  obtain ⟨V,dV,tV⟩ := pad b t
  have m := row_limit full dV s tV small
  have below (i : Z) : mass P i ≤ 13 :=
    (card_le_card (filter_subset_filter _ r)).trans (m i)
  have cap (i : Z) : mass D i ≤ 1320 := by
    have q := max_gap full s m i
    omega
  obtain ⟨j,_,g⟩ := exists_max_image univ (mass V) univ_nonempty
  obtain ⟨k',lk,uk,y,z⟩ := floors dV cap tV few (fun r => g r (mem_univ r))
  exact two_voids few zero u below lk uk y z p


end Last
end
end PrimeWindows.Gap.Extract.Modular
