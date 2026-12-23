import MovingPenalty

/-! A common fine paid on every miss beyond a fixed multiplicity.
Its denominator may grow as any fixed power of log log X. -/
namespace GapTwo.Moving
open Strip Filter Real
noncomputable section

theorem dominates_power {k : ℕ} (hk : 0 < k) {s : ℝ} (h : s < k)
    {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * (Drift.scale X)^s * ((Soft.twins X).card:ℝ) <
      (Miss.band X (k-1)).card := by
  have h1 : Tendsto (fun X => Drift.scale X ^ ((k:ℝ)-s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp Drift.scale_limit
  have h2 : Tendsto (fun X => (Drift.scale X / 2)^k) atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp (Drift.scale_limit.atTop_div_const (by norm_num))
  filter_upwards [beat hk,h1.eventually (eventually_gt_atTop
    ((((k:ℝ)+4)^k * C * 16) * 2 * (2:ℝ)^k)),h2.eventually (eventually_gt_atTop 2),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X b t u l
  apply b _ (by positivity)
  rw [Real.rpow_sub l,Real.rpow_natCast,lt_div_iff₀ (by positivity)] at t
  have w : ((k:ℝ)+4)^k * (C * (Drift.scale X)^s) * 16 * 2 < (Drift.scale X / 2)^k := by
    rw [div_pow,lt_div_iff₀ (by positivity)]
    convert t using 1
    ring
  linarith only [u,w]

def tail (K : ℕ) (D : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then 1 else if K ≤ n then -(1/D) else 0

theorem fixed_power (K : ℕ) (s : ℝ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, 0 < D → D ≤ C * (Drift.scale X)^s →
      Tail.total (tail K D) X < 0 := by
  obtain ⟨j,a⟩ := exists_nat_gt s
  let k := K + j + 1
  have p : 0 < k := by unfold k;omega
  have h : s < (k:ℝ) := a.trans_le (by exact_mod_cast (show j ≤ k by unfold k;omega))
  filter_upwards [dominates_power p h hc] with X b
  intro D d y
  have n (i : ℕ) (l : 2 ≤ i) : tail K D i ≤ 0 := by
    simp only [tail,if_neg (show i ≠ 1 by omega)]
    split <;> simp [d.le]
  have r (i : ℕ) (l : k-1+2 ≤ i) (_ : i ≤ k-1+5) : tail K D i ≤ -(1/D) := by
    unfold k at l
    simp [tail,show i ≠ 1 by omega,show K ≤ i by omega]
  refine (Miss.balance (k-1) (by simp [tail]) n r X).trans_lt (sub_neg.mpr ?_)
  rw [one_div,lt_inv_mul_iff₀ d]
  exact (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _)).trans_lt b

theorem nat_power (K n : ℕ) : ∀ᶠ X : ℕ in atTop,
    Tail.total (tail K ((Drift.scale X)^n)) X < 0 := by
  filter_upwards [fixed_power K n zero_lt_one,Drift.scale_limit.eventually
    (eventually_gt_atTop 0)] with X h l
  exact h _ (by positivity) (by rw [one_mul,Real.rpow_natCast])

#print axioms dominates_power
#print axioms fixed_power
#print axioms nat_power
end
end GapTwo.Moving
