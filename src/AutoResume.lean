import AutoStack

/-! Exact consequences in the language of monotone count inequalities.
The extremal assignment is a witness about those inequalities only.
It need not be realized by any actual prime interval. -/
namespace AutoStack
open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {truth : ι → ℕ}

theorem exact_bound (rs : List (Rule truth)) (u : ι → ℕ) (i : ι) (k : ℕ) :
    close rs u i ≤ k ↔ ∀ a, a ≤ u → Satisfies rs a → a i ≤ k := by
  obtain ⟨lo,yes,best⟩ := spec rs u
  exact ⟨fun h a p q => (best a p q i).trans h, fun h => h _ lo yes⟩

theorem tightens {rs ts : List (Rule truth)} (sub : ∀ r ∈ rs, r ∈ ts)
    {u v : ι → ℕ} (h : v ≤ u) :
    close ts v ≤ close rs u :=
  (spec rs u).2.2 _ ((spec ts v).1.trans h) fun r k =>
    (spec ts v).2.1 r (sub r k)

theorem same {rs ts : List (Rule truth)} (mem : ∀ r, r ∈ rs ↔ r ∈ ts)
    (u : ι → ℕ) : close rs u = close ts u :=
  le_antisymm (tightens (fun r => (mem r).mpr) le_rfl)
    (tightens (fun r => (mem r).mp) le_rfl)

theorem resume {rs ts : List (Rule truth)} (sub : ∀ r ∈ rs, r ∈ ts) (u : ι → ℕ) :
    close ts (close rs u) = close ts u := by
  refine le_antisymm (tightens (fun _ h => h) (spec rs u).1) ?_
  exact (spec ts _).2.2 _ (tightens sub le_rfl) (spec ts u).2.1

/-- Keep every old rule active after adding a new one. -/
theorem batch (rs ts : List (Rule truth)) (u : ι → ℕ) :
    close (rs ++ ts) (close rs u) = close (rs ++ ts) u ∧
    close (rs ++ ts) u ≤ close rs u ∧ close (rs ++ ts) u ≤ close ts u :=
  ⟨resume (fun _ k => List.mem_append_left _ k) u,
    tightens (fun _ k => List.mem_append_left _ k) le_rfl,
    tightens (fun _ k => List.mem_append_right _ k) le_rfl⟩

/-- For any other collection of measured quantities derived monotonically
from the table there is no need to re-run the optimization. -/
theorem consequence (rs : List (Rule truth)) (u : ι → ℕ)
    (f : (ι → ℕ) → ℕ) (mf : Monotone f) (k : ℕ) :
    f (close rs u) ≤ k ↔ ∀ a, a ≤ u → Satisfies rs a → f a ≤ k := by
  obtain ⟨lo,yes,best⟩ := spec rs u
  exact ⟨fun h a p q => (mf (best a p q)).trans h, fun h => h _ lo yes⟩

#print axioms exact_bound
#print axioms batch
#print axioms consequence

end AutoStack
