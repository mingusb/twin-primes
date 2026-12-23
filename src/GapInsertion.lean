import GapMargin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite insertion inequalities. The bound on the reciprocal sum is
a separate analytic input, so it can also be used before taking a limit. -/
namespace PrimeWindows.Gap
open Finset
noncomputable section

theorem fiber_bound {α : Type*} (s : Finset α) (μ a f : α → ℝ) {c : ℝ}
    (nonneg : ∀ i ∈ s, 0 ≤ μ i) (pos : ∀ i ∈ s, 0 < a i)
    (cap : ∑ i ∈ s, μ i / a i ≤ c) :
    (∑ i ∈ s, μ i*f i)^2 ≤ (∑ i ∈ s, μ i*a i*f i^2) * c := by
  have hf : ∀ i ∈ s, 0 ≤ μ i*a i*f i^2 :=
    fun i hi => mul_nonneg (mul_nonneg (nonneg i hi) (pos i hi).le) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (sum_nonneg hf))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hf
    (fun i hi => div_nonneg (nonneg i hi) (pos i hi).le) ?_
  intro i hi
  apply le_of_eq
  have he := (pos i hi).ne'
  field_simp

theorem distribute_length {ι : Type*} (s : Finset ι) (t : ι → ℝ) (H ε : ℝ) :
    ∑ i ∈ s, (H+ε-(∑ j ∈ s, t j)+(s.card:ℝ)*t i) = s.card*(H+ε) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

/-- For each site the outer sum runs over the possible retained roots.
An entry in the sum is a sum over insertions. Regrouping the weighted
squares by full root is the hypothesis called restore. -/
theorem insertion_bound {ι α β : Type*} (s : Finset ι) (r : ι → Finset α)
    (ins : ι → α → Finset β) (ρ : ι → α → ℝ) (μ a f : ι → α → β → ℝ)
    {c H ε δ : ℝ} (outer : ∀ i ∈ s, ∀ u ∈ r i, 0 ≤ ρ i u)
    (nonneg : ∀ i ∈ s, ∀ u ∈ r i, ∀ v ∈ ins i u, 0 ≤ μ i u v)
    (pos : ∀ i ∈ s, ∀ u ∈ r i, ∀ v ∈ ins i u, 0 < a i u v)
    (cap : ∀ i ∈ s, ∀ u ∈ r i, ∑ v ∈ ins i u, μ i u v / a i u v ≤ c)
    (restore : (∑ i ∈ s, ∑ u ∈ r i, ρ i u *
      ∑ v ∈ ins i u, μ i u v*a i u v*f i u v^2) = s.card*(H+ε)*δ) :
    (∑ i ∈ s, ∑ u ∈ r i, ρ i u * (∑ v ∈ ins i u, μ i u v*f i u v)^2) ≤
      s.card*(H+ε)*δ*c := by
  rw [← restore,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (fiber_bound _ _ _ _ (nonneg i hi u hu) (pos i hi u hu) (cap i hi u hu))
    (outer i hi u hu)

#print axioms fiber_bound
#print axioms distribute_length
#print axioms insertion_bound
end
end PrimeWindows.Gap
