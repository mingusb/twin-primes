import MovingPower

/-! For the graded score, every inverse power of log log X below
exponent one still loses eventually. Choose a multiplicity band
after the exponent, then take X to infinity with that band fixed. -/
namespace GapTwo.Graded
open Strip Filter Real
noncomputable section

def ratio (s : ℝ) (X : ℕ) := ((Drift.scale X)^s)⁻¹

theorem choose_band {s : ℝ} (b : s < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ s*((k:ℝ)+3) < k := by
  obtain ⟨n,h⟩ := exists_nat_gt (3*s/(1-s))
  rw [div_lt_iff₀ (by linarith)] at h
  refine ⟨n+2,by omega,?_⟩
  push_cast
  linarith only [b,h]

theorem grade {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) {k : ℕ} (p : 2 ≤ k) (X : ℕ) :
    Soft.score r X ≤ ((Soft.twins X).card:ℝ) -
      r^(k+3) * (Miss.band X (k-1)).card := by
  apply Miss.balance (f:=Soft.weight r) (k-1)
  · norm_num [Soft.weight]
  · intro i q
    have t : (2:ℝ) ≤ i := by exact_mod_cast q
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) (pow_nonneg a _)
  intro i l h
  have g : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
  rw [Soft.weight]
  have v := mul_le_mul_of_nonneg_right (show (2:ℝ) - i ≤ -1 by linarith)
    (pow_nonneg a (i-1))
  have w := pow_le_pow_of_le_one a b (show i-1 ≤ k+3 by omega)
  linarith only [v,w]

theorem failure {s : ℝ} (a : 0 ≤ s) (b : s < 1) :
    ∀ᶠ X : ℕ in atTop, Soft.score (ratio s X) X < 0 := by
  obtain ⟨k,p,h⟩ := choose_band b
  filter_upwards [Moving.dominates_power (show 0 < k by omega) h zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X t x
  have y := Real.one_le_rpow x.le a
  have v : 0 < Drift.scale X := by linarith
  have g : 0 < (Drift.scale X)^s := by positivity
  have u : ratio s X ≤ 1 := (inv_le_one_of_one_le₀ y)
  refine (grade (inv_nonneg.mpr g.le) u p X).trans_lt (sub_neg.mpr ?_)
  rw [inv_pow,lt_inv_mul_iff₀ (by positivity),←Real.rpow_mul_natCast v.le]
  simpa only [one_mul,Nat.cast_add,Nat.cast_ofNat] using t

#print axioms grade
#print axioms failure
end
end GapTwo.Graded
