module
public import GapAreaCells
public import GapRenewalCharge

@[expose] public section


/-! The continuous part of a marked-coordinate law. In this file
x is in billionths, while the integration variable in contribution
has already been divided by the threshold. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def part (H : ℝ → ℝ → ℝ) (y x : ℝ) := ∫ r in (0:ℝ)..x/y-1, H x r

structure Density (p : Cubic) (v : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (y : ℝ) : Prop where
  integrable : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Y → IntervalIntegrable g volume a b
  zero : ∀ x ∈ Icc 0 (Y:ℝ), x < y → g x ≤ 0
  measure : ∀ x ∈ Icc y (Y:ℝ), Contribution v (H x) (x/y)
  domination : ∀ x ∈ Icc y (Y:ℝ), g x ≤ curve p x * part H y x

theorem cuts : ∀ j : Fin 16,
    2*((limits[j.val]?.getD (0,0)).1) ∈ points := by decide +kernel

theorem in_grid (i : ℕ) : 2*(band i).1 ∈ points :=
  cuts ⟨group i,by unfold group; omega⟩

theorem weighted_range {p : Cubic} (valid : Valid p) {a b : ℕ} {k : ℝ}
    {g : ℝ → ℝ} (le : a ≤ b) (pos : 0 ≤ k) (last : b ∈ points)
    (integrable : IntervalIntegrable g volume a b)
    (upper : ∀ x ∈ Icc (a:ℝ) b, g x ≤ k * curve p x) :
    (∫ t in (a:ℝ)..b, g t) ≤ k * fromPoints p a (betweenPoints a b) := by
  have ar : (a:ℝ) ≤ b := by exact_mod_cast le
  have u := intervalIntegral.integral_mono_on ar integrable
    ((on_range p (Nat.cast_nonneg _) ar).const_mul k) upper
  rw [intervalIntegral.integral_const_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left (interval_cells valid le last) pos)

theorem continuous_budget {p : Cubic} (valid : Valid p) {v g : ℝ → ℝ} (h : Law v)
    {H : ℝ → ℝ → ℝ} {y : ℝ} (pos : 0 < y) (d : Density p v H g y)
    {a b : ℕ} (lo : (b:ℝ) ≤ y) (hi : y ≤ a) (ok : 2*a ≤ Y) (on : 2*a ∈ points) :
    15*(∫ t in (b:ℝ)..Y, g t) ≤ (continuousSum p a b:ℝ) := by
  have goal : Y ∈ points := by decide +kernel
  have hy : (2:ℝ)*y ≤ ((2*a:ℕ):ℝ) := by push_cast; linarith only [hi]
  have l : (b:ℝ) ≤ ((2*a:ℕ):ℝ) := by linarith only [lo,hy,pos]
  have r : ((2*a:ℕ):ℝ) ≤ Y := by exact_mod_cast ok
  have u := d.integrable _ _ (Nat.cast_nonneg b) l r
  have z := d.integrable _ _ (Nat.cast_nonneg _) r le_rfl
  have left := weighted_range valid (by exact_mod_cast l : b ≤ 2*a)
    (by norm_num : (0:ℝ) ≤ 1/15) on u (by
      intro x hx
      have nn : 0 ≤ curve p x := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      by_cases c : x < y
      · exact (d.zero x ⟨(Nat.cast_nonneg _).trans hx.1,hx.2.trans r⟩ c).trans (by positivity)
      have q : x ∈ Icc y (Y:ℝ) := ⟨le_of_not_gt c,hx.2.trans r⟩
      rw [mul_comm]
      exact (d.domination x q).trans (mul_le_mul_of_nonneg_left
        (short h ((one_le_div pos).mpr q.1) (d.measure x q)) nn))
  have right := weighted_range valid ok (by norm_num : (0:ℝ) ≤ 0.582/15) goal z (by
      intro x hx
      have nn : 0 ≤ curve p x := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have q : x ∈ Icc y (Y:ℝ) := ⟨by linarith only [hy,hx.1,pos],hx.2⟩
      rw [mul_comm]
      exact (d.domination x q).trans (mul_le_mul_of_nonneg_left
        (long h ((le_div_iff₀ pos).mpr (hy.trans hx.1)) (d.measure x q)) nn))
  rw [←intervalIntegral.integral_add_adjacent_intervals u z]
  have t := up_cast (582 * fromPoints p (2*a) (betweenPoints (2*a) Y)) 1000 (by decide)
  push_cast at t
  unfold continuousSum
  rw [Nat.cast_add]
  linarith only [t,left,right]

#print axioms cuts
#print axioms continuous_budget

end
end PrimeWindows.Gap.Renewal
