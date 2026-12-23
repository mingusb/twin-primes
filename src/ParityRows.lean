import PointsToTwins

/-! Apply the same two divisor cuts to a comparison population in which
p is not required to be prime. The model is a test of sieve information. -/
namespace ShiftTest.ParityRows
open Finset ArithmeticFunction Classical
noncomputable section

/-- Local correction for the missing class at each odd prime.
A constant depending only on X cancels in the ratio. -/
def weight (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else
    ∏ q ∈ n.primeFactors with 2 < q, ((q:ℝ)-1) / (q-2)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  split
  · exact le_rfl
  refine prod_nonneg fun q hq => ?_
  have v : (2:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
  exact div_nonneg (by linarith) (by linarith)

def parityMass (g : ℕ → ℝ) (j X : ℕ) (cut : ℕ → Prop) :=
  ∑ p ∈ band X, if cardFactors (p+2) % 2 = j ∧ cut (p+2) then g (p+2) else 0

def wide (X n : ℕ) := 2*X+2 < n.minFac^5
def loose (g : ℕ → ℝ) (j X : ℕ) := parityMass g j X (wide X)
def strict (g : ℕ → ℝ) (j X : ℕ) := parityMass g j X closeFactors
def points (g : ℕ → ℝ) (j X : ℕ) := 20 * (strict g j X / loose g j X) - 1

def bucket (g : ℕ → ℝ) (k X : ℕ) :=
  ∑ p ∈ band X, if cardFactors (p+2) = k ∧ wide X (p+2) then g (p+2) else 0

def narrowTwo (g : ℕ → ℝ) (X : ℕ) :=
  ∑ p ∈ band X, if cardFactors (p+2) = 2 ∧ closeFactors (p+2) then g (p+2) else 0

theorem wide_factors {p X : ℕ} (u : p ∈ band X) (v : wide X (p+2)) :
    0 < cardFactors (p+2) ∧ cardFactors (p+2) < 5 := by
  have a := (inside.mp u).2
  exact ⟨cardFactors_pos_iff_one_lt.mpr (by omega),
    ShiftParity.countLimit (by omega) ((by omega : p+2 ≤ 2*X+2).trans_lt v)⟩

theorem narrow_factors (p : ℕ) (v : closeFactors (p+2)) :
    0 < cardFactors (p+2) ∧ cardFactors (p+2) < 3 :=
  ⟨cardFactors_pos_iff_one_lt.mpr (by omega),
    ShiftParity.countLimit (by omega) (close_cube (by omega) v)⟩

theorem loose_even (g : ℕ → ℝ) (X : ℕ) :
    loose g 0 X = bucket g 2 X + bucket g 4 X := by
  unfold loose parityMass bucket
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : wide X (p+2)
  · obtain ⟨lo,hi⟩ := wide_factors hp h
    interval_cases cardFactors (p+2) <;> simp [h]
  simp [h]

theorem loose_odd (g : ℕ → ℝ) (X : ℕ) :
    loose g 1 X = bucket g 1 X + bucket g 3 X := by
  unfold loose parityMass bucket
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : wide X (p+2)
  · obtain ⟨lo,hi⟩ := wide_factors hp h
    interval_cases cardFactors (p+2) <;> simp [h]
  simp [h]

theorem strict_even (g : ℕ → ℝ) (X : ℕ) : strict g 0 X = narrowTwo g X := by
  unfold strict parityMass narrowTwo
  apply sum_congr rfl
  intro p _
  by_cases h : closeFactors (p+2)
  · have := narrow_factors p h
    rcases (show cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 2 by omega) with e|e <;>
      simp [h,e]
  simp [h]

theorem strict_odd (g : ℕ → ℝ) (X : ℕ) : strict g 1 X = bucket g 1 X := by
  unfold strict parityMass bucket
  apply sum_congr rfl
  intro p hp
  by_cases e : cardFactors (p+2) = 1
  · have h := cardFactors_eq_one_iff_prime.mp e
    have v : closeFactors (p+2) := by
      rw [closeFactors,h.minFac_eq]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have a : wide X (p+2) :=
      lt_of_lt_of_le (fourth (inside.mp hp).1 v)
        (Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide : 4 ≤ 5))
    simp [e,v,a]
  by_cases h : closeFactors (p+2)
  · have := narrow_factors p h
    simp [show cardFactors (p+2) = 2 by omega]
  simp [h,e]

#print axioms weight_nonneg
#print axioms loose_even
#print axioms loose_odd
#print axioms strict_even
#print axioms strict_odd
end
end ShiftTest.ParityRows
