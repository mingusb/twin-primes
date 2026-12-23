module
public import LastDouble

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last
/-- Numerical part of the cover argument. It only needs the terminal
pair condition for the two finite covers supplied to it. -/
theorem accounting {N G : ℕ} {A B D : Finset ℕ} (zero : 0 ∈ D)
    (dec : D.card ≤ G+1) (k : A.card ≤ 90) (b : B.card ≤ 78)
    (s : ∀ r, N ≤ ways A D r) (t : ∀ r, r ≠ 0 → N ≤ ways B D r)
    (last : ∀ ne : A.Nonempty, A.card = 90 →
      let C := range (7*N) \ sums (A.erase (A.max' ne)) D
      ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D) :
    244*N ≤ 3120*(G + 1) + 78 ∧
      47*N < 600*(G + 1)+24 ∧
      (31200 < N → 47*N < 600*(G + 1)) := by
  by_contra! low
  have few : 600 * D.card ≤ 47*N := by
    by_contra! h
    have m := low (by omega)
    have q := m (by omega)
    omega
  have nn : 0 < N := by
    by_contra! h
    have m := low (by omega)
    have q := m (by omega)
    omega
  have small : 1092 * D.card < 86*N := by omega
  have full : A.card = 90 := by
    have w := (Nat.add_le_add_left (s 0) (6*N)).trans (height s 0)
    by_contra! e
    have g := w.trans (Nat.mul_le_mul_right D.card (show A.card ≤ 89 by omega))
    omega
  have ne : A.Nonempty := card_pos.mp (by omega)
  let P := A.erase (A.max' ne)
  let C := range (7*N) \ sums P D
  have u : P.card=89 := by
    unfold P
    rw [card_erase_of_mem (max'_mem _ _),full]
  have r : P ⊆ A := erase_subset ..
  have p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D := last ne full
  obtain ⟨V,dV,tV⟩ := pad b t
  have m := row_limit full dV s tV small
  have below (i : Z) : mass P i ≤ 13 :=
    (card_le_card (filter_subset_filter _ r)).trans (m i)
  have whole : 244*N ≤ 3120*(G + 1) + 78 := by
    obtain ⟨δ,c⟩ := min_gap dV tV
    obtain ⟨i,w,g⟩ := overlap u below δ
    have q := two_slices dV zero p (max_gap full s m) c i
    have d : 80*N ≤ ways V C (i+δ) + 1014*D.card := residual u below dV tV w
    have f : 80*N ≤ ways V C i + 1014*D.card := residual u below dV tV g
    change ways V C (i+δ) + ways V C i + 84*N ≤ 1092*D.card + 78 at q
    omega
  have q0 := low whole
  have a11 (i : Z) : 600*mass D i ≤ 11*N := by
    have h := max_gap full s m i
    change N + mass D i ≤ 13*D.card at h
    omega
  obtain ⟨j,_,mV⟩ := exists_max_image univ (mass V) univ_nonempty
  have peak := focus dV a11 tV few nn (fun i => mV i (mem_univ i))
  have a35 := either dV a11 tV few peak
  obtain ⟨i,w,g⟩ := overlap u below j
  have q := combined_slices dV zero p a35 i
  have d : 80*N ≤ ways V C (i+j) + 1014*D.card := residual u below dV tV w
  have f : 80*N ≤ ways V C i + 1014*D.card := residual u below dV tV g
  have z : 47*N < 600*(G+1)+24 := by omega
  obtain ⟨n,_⟩ := q0 z
  omega

#print axioms accounting

end Last

end
end PrimeWindows.Gap.Extract.Modular
