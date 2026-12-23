module
public import GapSmooth
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! For a translate without small divisors, encode a full root by the
subset of matching prime divisors and its 34 unmatched coordinates.
Take absolute values only after the small-prime energy was removed. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
abbrev RootCode := Finset ℕ × (Fin 34 → ℕ)

theorem code_bound {α : Type} (R : Finset α) (live U : Finset ℕ)
    (encode : α → RootCode)
    (inj : Set.InjOn encode R)
    (sub : ∀ i ∈ R, (encode i).1 ⊆ live ∧ ∀ j, (encode i).2 j ∈ U)
    (part : α → ℝ) (h : ℕ → ℝ) (nn : ∀ i, 0 ≤ h i)
    (mass : ∑ i ∈ U, h i ≤ 1) {A : ℝ} (pos : 0 ≤ A)
    (point : ∀ i ∈ R, |part i| ≤ A * ∏ j, h ((encode i).2 j)) :
    |∑ i ∈ R, part i| ≤ 2^live.card * A := by
  let all := live.powerset ×ˢ Fintype.piFinset (fun _ : Fin 34 => U)
  let price := fun z : RootCode => A * ∏ j, h (z.2 j)
  have fits : R.image encode ⊆ all := by
    intro z m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := sub _ hi
    exact mem_product.mpr ⟨mem_powerset.mpr a,Fintype.mem_piFinset.mpr b⟩
  calc
    _ ≤ ∑ i ∈ R, |part i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ R.image encode, price z := by
      rw [sum_image inj]
      exact sum_le_sum point
    _ ≤ ∑ z ∈ all, price z :=
      sum_le_sum_of_subset_of_nonneg fits fun _ _ _ =>
        mul_nonneg pos (prod_nonneg fun _ _ => nn _)
    _ = (2:ℝ)^live.card * (A * (∑ i ∈ U, h i)^34) := by
      unfold all price
      rw [sum_product]
      dsimp only
      rw [sum_const,nsmul_eq_mul,card_powerset,←mul_sum,←sum_pow']
      norm_cast
    _ ≤ _ := by
      have a := pow_le_one₀ (sum_nonneg (s := U) (fun i _ => nn i)) mass (n := 34)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right pos a) (by positivity)

/-- Each live prime uses at least η of the total logarithmic length.
The 34 shifted integers are each at most the square of the scale. -/
theorem live_count {η : ℝ} (pos : 0 < η) {k : ℕ} (slack : 68 ≤ k*η)
    {live : Finset ℕ} (t : ℕ → ℝ)
    (large : ∀ i ∈ live, η ≤ t i) (total : ∑ i ∈ live, t i ≤ 68) :
    live.card ≤ k := by
  have h : (live.card:ℝ)*η ≤ k*η := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum large).trans (total.trans slack)
  exact Nat.cast_le.mp (le_of_mul_le_mul_right h pos)

#print axioms code_bound
#print axioms live_count
end
end PrimeWindows.Gap.Bare
