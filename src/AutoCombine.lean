import AutoJoint
import Mathlib.Order.Interval.Finset.Nat

/-! The fast search is also an exact preprocessor for arbitrary finite
relations. It can be bypassed without changing any answer. -/
namespace AutoStack
open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {truth : ι → ℕ}

def Rule.test (r : Rule truth) : Test truth :=
  ⟨fun v => decide (v r.target ≤ r.bound v),decide_eq_true r.valid⟩

def box (u : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => Iic (u i))

theorem box_iff {u a : ι → ℕ} : a ∈ box u ↔ a ≤ u := by
  simp only [box,Fintype.mem_piFinset,mem_Iic,Pi.le_def]

theorem scan_iff {u a : ι → ℕ} {rs : List (Rule truth)} {ts : List (Test truth)} :
    a ∈ compatible (box u) (rs.map Rule.test ++ ts) ↔
      a ≤ u ∧ Satisfies rs a ∧ ∀ t ∈ ts, t.check a = true := by
  rw [support,box_iff,List.forall_mem_append]
  simp [Satisfies,Rule.test]

theorem prune (u : ι → ℕ) (rs : List (Rule truth)) (ts : List (Test truth)) :
    compatible (box (close rs u)) (rs.map Rule.test ++ ts) =
      compatible (box u) (rs.map Rule.test ++ ts) := by
  ext a
  rw [scan_iff,scan_iff]
  obtain ⟨lo,_,best⟩ := spec rs u
  exact ⟨fun k => ⟨k.1.trans lo,k.2⟩,fun k => ⟨best a k.1 k.2.1,k.2⟩⟩

def optimize (u : ι → ℕ) (rs : List (Rule truth)) (ts : List (Test truth)) (i : ι) :=
  if ts.isEmpty then close rs u i
  else (compatible (box (close rs u)) (rs.map Rule.test ++ ts)).sup (fun a => a i)

theorem optimize_iff (u : ι → ℕ) (rs : List (Rule truth)) (ts : List (Test truth))
    (i : ι) (k : ℕ) : optimize u rs ts i ≤ k ↔
    ∀ a, a ≤ u → Satisfies rs a → (∀ t ∈ ts, t.check a = true) → a i ≤ k := by
  cases ts with
  | nil => simp [optimize,exact_bound]
  | cons t ts =>
    simp only [optimize,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,prune,
      Finset.sup_le_iff,scan_iff,and_imp]

theorem guaranteed {u : ι → ℕ} (h : truth ≤ u)
    (rs : List (Rule truth)) (ts : List (Test truth)) : truth ≤ optimize u rs ts := by
  intro i
  exact (optimize_iff u rs ts i _).mp le_rfl truth h (fun r _ => r.valid)
    (fun t _ => t.valid)

theorem upgrade {u v : ι → ℕ} {rs rs' : List (Rule truth)} {ts ts' : List (Test truth)}
    (initial : v ≤ u) (rr : ∀ r ∈ rs, r ∈ rs') (tt : ∀ t ∈ ts, t ∈ ts') :
    optimize v rs' ts' ≤ optimize u rs ts := by
  intro i
  apply (optimize_iff ..).mpr
  intro a cap good hit
  apply (optimize_iff u rs ts i _).mp le_rfl a (cap.trans initial)
  · exact fun r k => good r (rr r k)
  · exact fun t k => hit t (tt t k)

#print axioms prune
#print axioms optimize_iff
#print axioms guaranteed
#print axioms upgrade

end AutoStack
