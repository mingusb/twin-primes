import MissCount
import TailBlocks

/-! There is no sufficiently small positive *fixed* penalty on four
consecutive composite multiplicities. The quantifier over denominators
comes before the starting point for the asymptotic statement. -/
namespace GapTwo.Miss
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem dominate (j : ℕ) {D : ℝ} (d : 0 < D) :
    ∀ᶠ X : ℕ in atTop, D * ((Soft.twins X).card:ℝ) < (band X j).card := by
  filter_upwards [Bill.upper,abundant j (D*16)] with X t u
  exact (mul_le_mul_of_nonneg_left t d.le).trans_lt (by rwa [mul_assoc] at u)

theorem balance {f : ℕ → ℝ} (j : ℕ) (a : f 1 ≤ 1) (b : ∀ k ≥ 2, f k ≤ 0)
    {δ : ℝ} (e : ∀ k, j+2 ≤ k → k ≤ j+5 → f k ≤ -δ) (X : ℕ) :
    Tail.total f X ≤ ((Soft.twins X).card:ℝ) - δ * (band X j).card := by
  rw [Tail.total,Soft.twins,band,←sum_boole,←sum_boole,Finset.mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro p _
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  simp only [←cardFactors_eq_one_iff_prime]
  generalize cardFactors (p+2) = k at v ⊢
  by_cases t : k = 1
  · subst k
    simp [show ¬j+2 ≤ 1 by omega,a]
  rw [if_neg t]
  split
  next w => simpa using e k w.1 w.2
  simpa using b k (by omega)

theorem failure {f : ℕ → ℝ} (j : ℕ) (a : f 1 ≤ 1) (b : ∀ k ≥ 2, f k ≤ 0)
    {δ : ℝ} (d : 0 < δ) (e : ∀ k, j+2 ≤ k → k ≤ j+5 → f k ≤ -δ) :
    ∀ᶠ X : ℕ in atTop, Tail.total f X < 0 := by
  filter_upwards [dominate j (inv_pos.mpr d)] with X h
  rw [inv_mul_lt_iff₀ d] at h
  exact (balance j a b e X).trans_lt (sub_neg.mpr h)

def fixed (D : ℕ) (k : ℕ) : ℝ :=
  if k = 1 then 1 else if 3 ≤ k ∧ k ≤ 6 then -(1/(D:ℝ)) else 0

theorem every_denominator (D : ℕ) (h : 0 < D) :
    ∀ᶠ X : ℕ in atTop, Tail.total (fixed D) X < 0 := by
  apply failure (δ:=1/(D:ℝ)) 1 (by simp [fixed]) _ (by positivity)
  · intro k l u
    simp [fixed,show k ≠ 1 by omega,show 3 ≤ k ∧ k ≤ 6 by omega]
  intro k l
  simp only [fixed,if_neg (show k ≠ 1 by omega)]
  split <;> simp

#print axioms dominate
#print axioms failure
#print axioms every_denominator
end
end GapTwo.Miss
