module
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace PrimeWindows.Gap.Frequency
open Finset Filter
/-- A uniform eventual assertion follows from its assertion for every
single admissible choice of one residue per wheel level. -/
theorem uniform_index {allowed : ℕ → Finset ℕ} {cutoff : ℕ → ℕ}
    (grows : Tendsto cutoff atTop atTop) (adm : ∀ t, (allowed t).Nonempty) (A : ℕ → ℕ → Prop)
    (s : ∀ c : ℕ → ℕ, (∀ t, c t ∈ allowed t) → ∀ᶠ x in atTop, A x (c (cutoff x))) :
    ∀ᶠ x in atTop, ∀ i ∈ allowed (cutoff x), A x i := by
  let Bad (t i : ℕ) := ∃ x : ℕ, cutoff x = t ∧ ¬ A x i
  have u : ∀ t : ℕ, ∃ i ∈ allowed t,
      (∃ j ∈ allowed t, Bad t j) → Bad t i := by
    intro t
    by_cases e : ∃ j ∈ allowed t, Bad t j
    · obtain ⟨j,m,v⟩ := e
      exact ⟨j,m,fun _ => v⟩
    obtain ⟨j,m⟩ := adm t
    exact ⟨j,m,fun h => (e h).elim⟩
  let c := fun t => (u t).choose
  have f : ∀ t, c t ∈ allowed t := fun t => (u t).choose_spec.1
  have g := fun t => (u t).choose_spec.2
  have hh := eventually_atTop.mp (s c f)
  let N : ℕ := hh.choose
  have h : ∀ y ≥ N, A y (c (cutoff y)) := hh.choose_spec
  refine (grows.eventually (eventually_gt_atTop ((range N).sup cutoff))).mono ?_
  intro x gt i hi
  apply Classical.byContradiction
  intro w
  have fail : ∃ j ∈ allowed (cutoff x), Bad (cutoff x) j := ⟨i,hi,x,rfl,w⟩
  have r : ∃ y, cutoff y = cutoff x ∧ ¬ A y (c (cutoff x)) := g (cutoff x) fail
  apply r.elim
  intro y hy
  have q : N ≤ y := by
    apply le_of_not_gt
    intro small
    have l : cutoff y ≤ (range N).sup cutoff := Finset.le_sup (f:=cutoff) (mem_range.mpr small)
    exact (not_le.mpr gt) (hy.1 ▸ l)
  have j := h y q
  rw [hy.1] at j
  exact hy.2 j

#print axioms uniform_index
end PrimeWindows.Gap.Frequency
