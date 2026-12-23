import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SieveWeights

def hits (n : ℕ) : ℕ :=
  (if n.Prime then 1 else 0) + (if (n+2).Prime then 1 else 0)

def before (n : ℕ) := (if 3 ∣ n+2 then 1 else 2 : ℕ)^2
def after (n : ℕ) := (if 3 ∣ n+2 then 2 else 1 : ℕ)^2

def totals (w : ℕ → ℕ) :=
  let xs := [17, 19, 21, 23, 25]
  ((xs.map (fun n => w n * hits n)).sum, (xs.map w).sum)

theorem reversal :
    totals before = (17, 14) ∧ totals after = (8, 11) ∧
    (totals before).2 < (totals before).1 ∧
    (totals after).1 < (totals after).2 := by decide

section
variable {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mean (s : Finset I) (c w : I → K) :=
  (∑ i ∈ s, w i * c i) / ∑ i ∈ s, w i

theorem change_iff (s : Finset I) (c w v : I → K) (hv : 0 < ∑ i ∈ s, v i) :
    mean s c w ≤ mean s c v ↔
    0 ≤ ∑ i ∈ s, v i * (c i - mean s c w) := by
  unfold mean
  rw [le_div_iff₀ hv]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_nonneg]
  rw [mul_comm]

end

variable {A B : Type*} [LinearOrder B] (score : A → B)

def retain (w v : A) := if score w < score v then v else w

theorem retain_score (w v : A) :
    score (retain score w v) = max (score w) (score v) := by
  unfold retain
  split
  · exact (max_eq_right (le_of_lt ‹_›)).symm
  · exact (max_eq_left (le_of_not_gt ‹_›)).symm

theorem batch (w : A) (vs : List A) :
    ∀ u ∈ w :: vs, score u ≤ score (vs.foldl (retain score) w) := by
  induction vs generalizing w with
  | nil => simp
  | cons v vs ih =>
    intro u hu
    have step := ih (retain score w v)
    have h := step _ List.mem_cons_self
    rw [retain_score score w v] at h
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact (le_max_left _ _).trans h
    · exact (le_max_right _ _).trans h
    · exact step u (List.mem_cons_of_mem _ hu)

#print axioms reversal
#print axioms change_iff
#print axioms batch
end SieveWeights
