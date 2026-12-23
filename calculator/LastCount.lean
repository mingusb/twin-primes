import LockResult

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last
theorem by_two_slots {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    (244*N ≤ 3120*(Tally E 0 L + 1) + 78 ∧
      47*N < 600*(Tally E 0 L + 1)+24 ∧
      (31200 < N → 47*N < 600*(Tally E 0 L + 1))) ∧
      (N=71428 → 5596 ≤ Tally E 0 L) := by
  have dec := restrict (E:=E) L
  let I := range (7*N)
  let J := I.filter fun i : ℕ => (i:Z) ≠ 0
  let D := allowed E L
  have zero : 0 ∈ D := mem_insert_self ..
  obtain ⟨A,kA,fA,cA⟩ := greedy I D zero
  obtain ⟨B,kB,fB,cB⟩ := greedy J D zero
  have u := avoiding (N:=N) h kA fA
  have v := avoiding (N:=N) h (kB.trans (filter_subset _ _)) fB
  have b : B.card ≤ 78 := by
    have g : B ⊆ B.filter fun i : ℕ => (i:Z) ≠ 0 :=
      fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (kB hi)).2⟩
    exact (card_le_card g).trans (capped a v 0)
  have k : A.card ≤ 90 := by
    by_contra! q
    exact u (Extract.even a _ q)
  have s (r : Z) : N ≤ ways A D r := lower fun _ m _ => cA m
  have t (r : Z) (g : r ≠ 0) : N ≤ ways B D r := lower fun _ m e =>
    cB (mem_filter.mpr ⟨m,e.symm ▸ g⟩)
  apply marked zero dec k b s t
  intro ne full
  let P := A.erase (A.max' ne)
  intro C
  have u : P.card=89 := by
    unfold P
    rw [card_erase_of_mem (max'_mem _ _),full]
  have r : P ⊆ A := erase_subset ..
  have e : ¬ Meets (· ∈ allowed E L) P := fun y => fA (y.enlarge r)
  intro i hi j hj ij
  exact pair a h (r.trans kA) u e (fun _ w m => fresh ne cA w m)
    (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 ij

theorem alternatives {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    244*N ≤ 3120*(Tally E 0 L + 1) + 78 ∧
      47*N < 600*(Tally E 0 L + 1)+24 ∧
      (31200 < N → 47*N < 600*(Tally E 0 L + 1)) := by
  exact (by_two_slots a h).1

theorem threshold {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    244*N ≤ 3120*(Tally E 0 L + 1) + 78 :=
  (alternatives a h).1

theorem uniform {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2) :
    47*N < 600*(Tally E 0 L + 1)+24 :=
  (alternatives a h).2.1

theorem stronger {E : ℕ → Prop} (a : Captures E) {N L : ℕ} (h : 14*N ≤ L+2)
    (n : 31200 < N) : 47*N < 600*(Tally E 0 L + 1) :=
  (alternatives a h).2.2 n

theorem result {E : ℕ → Prop} (a : Captures E) :
    5596 ≤ Tally E 0 1000000 :=
  (by_two_slots a (N:=71428) (L:=1000000) (by decide)).2 rfl
#print axioms threshold
#print axioms result

end Last

end
end PrimeWindows.Gap.Extract.Modular
