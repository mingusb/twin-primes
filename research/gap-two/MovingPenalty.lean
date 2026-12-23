import MovingCount

/-! Compare against the observed number of twin starts in the same
interval, even when that cardinality is zero. The constants here are
sufficient for failure. They are not claimed to be sharp. -/
namespace GapTwo.Moving
open Strip Filter Real
noncomputable section

theorem positive {X : ℕ} (x : 1 < X) : 0 < forecast X := by
  have c := positive_c₂
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by linarith only [show 1 < (X:ℝ) by exact_mod_cast x]
  unfold forecast; positivity

theorem beat {k : ℕ} (hk : 0 < k) : ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, 0 ≤ D →
    ((k:ℝ)+4)^k * D * 16 < (Drift.scale X/2)^k - 1 →
    D * ((Soft.twins X).card:ℝ) < (Miss.band X (k-1)).card := by
  filter_upwards [Bill.upper,growth hk,eventually_gt_atTop 1] with X b g x
  intro D d h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((k:ℝ)+4)^k by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_lt (by
    rw [←mul_assoc]
    exact (mul_lt_mul_of_pos_right h (positive x)).trans_le g)

theorem square_36 : ∀ᶠ X : ℕ in atTop,
    (Drift.scale X)^2 / 5000 * ((Soft.twins X).card:ℝ) < (Miss.band X 1).card := by
  filter_upwards [beat (k:=2) (by decide),Drift.scale_limit.eventually
    (eventually_gt_atTop 3)] with X h l
  apply h _ (by positivity)
  norm_num
  nlinarith

theorem square_47 : ∀ᶠ X : ℕ in atTop,
    (Drift.scale X)^2 * ((Soft.twins X).card:ℝ) < (Miss.band X 2).card := by
  filter_upwards [beat (k:=3) (by decide),Drift.scale_limit.eventually
    (eventually_gt_atTop 50000)] with X h l
  apply h _ (by positivity)
  norm_num
  nlinarith only [mul_lt_mul_of_pos_right l (sq_pos_of_pos (show 0 < Drift.scale X by linarith)),
    show 1 < (Drift.scale X)^2 by nlinarith]

def penalty (j : ℕ) (D : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 1 else if j+2 ≤ k ∧ k ≤ j+5 then -(1/D) else 0

theorem negative {X j : ℕ} {D : ℝ} (d : 0 < D)
    (b : D * ((Soft.twins X).card:ℝ) < (Miss.band X j).card) :
    Tail.total (penalty j D) X < 0 := by
  have e : ∀ k ≥ 2, penalty j D k ≤ 0 := by
    intro k l
    simp only [penalty,if_neg (show k ≠ 1 by omega)]
    split <;> simp [d.le]
  have u (k : ℕ) (a : j+2 ≤ k) (c : k ≤ j+5) : penalty j D k ≤ -(1/D) := by
    simp [penalty,show k ≠ 1 by omega,a,c]
  refine (Miss.balance j (by simp [penalty]) e u X).trans_lt (sub_neg.mpr ?_)
  rwa [one_div,lt_inv_mul_iff₀ d]

theorem loss_36 : ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, 0 < D → D ≤ (Drift.scale X)^2 / 5000 →
    Tail.total (penalty 1 D) X < 0 := by
  filter_upwards [square_36] with X b
  intro D d h
  exact negative d ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_lt b)

theorem loss_47 : ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, 0 < D → D ≤ (Drift.scale X)^2 →
    Tail.total (penalty 2 D) X < 0 := by
  filter_upwards [square_47] with X b
  intro D d h
  exact negative d ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_lt b)

#print axioms beat
#print axioms square_36
#print axioms square_47
#print axioms loss_36
#print axioms loss_47
end
end GapTwo.Moving
