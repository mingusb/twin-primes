import MarginTest

/-! Compare the true ratio at the specified two arguments with larger moments
on exactly the same set of prime starts, without a multiplicity cutoff. -/
namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def ratio (X : ℕ) := Soft.mass (ratioRate X) X / Soft.mass (ratioRate X / 2) X

theorem tangent {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (n : ℕ) :
    ((n:ℝ)+1) * y^n * t ≤ t^(n+1) + (n:ℝ) * y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ t (n+1), pow_succ y (n+1), pow_succ y n] at *
    linarith only [mul_le_mul_of_nonneg_left ih ht, mul_nonneg
      (by positivity : 0 ≤ ((n:ℝ)+1) * y^n) (sq_nonneg (t-y))]

theorem sum_power {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (n X : ℕ)
    (h : y * Soft.mass u X ≤ Soft.mass (2*u) X) :
    y^(n+1) * Soft.mass u X ≤ Soft.mass (2^(n+1)*u) X := by
  have g : ((n:ℝ)+1)*y^n * Soft.mass (2*u) X ≤
      Soft.mass (2^(n+1)*u) X + ((n:ℝ)*y^(n+1))*Soft.mass u X := by
    simp only [Soft.mass,Tail.total,Finset.mul_sum,←sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    let j := cardFactors (p+2)-1
    have z := mul_le_mul_of_nonneg_right
      (tangent (by positivity : 0 ≤ (2:ℝ)^j) hy n) (pow_nonneg hu j)
    rw [mul_pow,mul_pow,←pow_mul, mul_comm (n+1),pow_mul]
    simpa only [j, add_mul, mul_assoc] using z
  have v := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)+1)*y^n)
  rw [pow_succ y n] at g ⊢
  linarith only [v,g]

theorem rate_small : ∀ᶠ X : ℕ in atTop, 0 < ratioRate X ∧ ratioRate X ≤ 1 := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X l
  have p : 0 < 2 * Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr p, (div_le_one p).mpr (by linarith)⟩

theorem mass_floor : ∀ᶠ X : ℕ in atTop,
    hurdle X / 8 ≤ Soft.mass (ratioRate X/2) X := by
  filter_upwards [Pool.eligible,rate_small,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X e h l
  have a : 0 ≤ ratioRate X / 2 := by linarith only [h.1]
  have b : ratioRate X / 2 ≤ 1 := by linarith only [h.2]
  refine le_trans (b:=((Pool.survivors 2 X).card:ℝ)*(ratioRate X/2)^4) ?_ ?_
  · unfold hurdle ratioRate
    field_simp
    linarith only [e]
  rw [←nsmul_eq_mul,←sum_const,Soft.mass,Tail.total]
  have z (p : ℕ) (_ : p ∈ primes X) (_ : p ∉ Pool.survivors 2 X) :
      0 ≤ (ratioRate X/2)^(cardFactors (p+2)-1) := pow_nonneg a _
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) z)
  intro p m
  obtain ⟨_,_,u⟩ := mem_filter.mp m
  exact pow_le_pow_of_le_one a b (by omega)

theorem ratio_valid : ∀ᶠ X : ℕ in atTop,
    0 < Soft.mass (ratioRate X/2) X ∧ 0 ≤ ratio X ∧ (passes X ↔ ratio X < 2) := by
  filter_upwards [mass_floor,floor,rate_small] with X a b v
  have p := (show 0 < hurdle X/8 by linarith only [b.1]).trans_le a
  have q : 0 ≤ Soft.mass (ratioRate X) X := by
    unfold Soft.mass Tail.total
    exact sum_nonneg fun _ _ => pow_nonneg v.1.le _
  exact ⟨p,div_nonneg q p.le,(div_lt_iff₀ p).symm⟩

#print axioms sum_power
#print axioms ratio_valid
end
end GapTwo.Moments
