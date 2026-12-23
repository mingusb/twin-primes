import AutoResume
import Mathlib.Data.Finset.Max

/-! Arbitrary certified relations on finite tables, including non-monotone
ones. Keep the joint support until the last operation. Projection too early
can discard a dependence that a later fact will need. -/
namespace AutoStack
open Finset

variable {α : Type*} {realized : α}

structure Test (realized : α) where
  check : α → Bool
  valid : check realized = true

def compatible (d : Finset α) (ts : List (Test realized)) :=
  d.filter (fun z => ts.all (fun t => t.check z))

theorem present {d : Finset α} (h : realized ∈ d) (ts : List (Test realized)) :
    realized ∈ compatible d ts :=
  mem_filter.mpr ⟨h,List.all_eq_true.mpr fun t _ => t.valid⟩

theorem support {d : Finset α} {ts : List (Test realized)} {z : α} :
    z ∈ compatible d ts ↔ z ∈ d ∧ ∀ t ∈ ts, t.check z = true := by
  simp [compatible,List.all_eq_true]

theorem cumulative (d : Finset α) (ts us : List (Test realized)) :
    compatible (compatible d ts) us = compatible d (ts ++ us) := by
  ext z
  simp only [support,List.forall_mem_append,and_assoc]

variable {d : Finset α}

def peak (_h : realized ∈ d) (ts : List (Test realized)) (f : α → ℕ) :=
  (compatible d ts).sup f

theorem peak_iff (h : realized ∈ d) (ts : List (Test realized)) (f : α → ℕ) (k : ℕ) :
    peak h ts f ≤ k ↔ ∀ z ∈ d, (∀ t ∈ ts, t.check z = true) → f z ≤ k := by
  simp only [peak,Finset.sup_le_iff,support,and_imp]

theorem attained (h : realized ∈ d) (ts : List (Test realized)) (f : α → ℕ) :
    ∃ z ∈ compatible d ts, f z = peak h ts f := by
  obtain ⟨z,hz,e⟩ := exists_max_image (compatible d ts) f ⟨_,present h ts⟩
  exact ⟨z,hz,le_antisymm (le_sup hz) (Finset.sup_le e)⟩

theorem justified (h : realized ∈ d) (ts : List (Test realized)) (f : α → ℕ) :
    f realized ≤ peak h ts f :=
  Finset.le_sup (present h ts)

theorem more (h : realized ∈ d) (ts us : List (Test realized))
    (incl : ∀ t ∈ ts, t ∈ us) (f : α → ℕ) :
    peak h us f ≤ peak h ts f :=
  Finset.sup_le fun _ hu => Finset.le_sup (support.mpr
    ⟨(support.mp hu).1,fun t k => (support.mp hu).2 t (incl t k)⟩)

#print axioms cumulative
#print axioms peak_iff
#print axioms attained
#print axioms more

end AutoStack
