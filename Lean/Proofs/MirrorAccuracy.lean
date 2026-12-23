module
public import MirrorRatio

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {D : ℕ → ℕ} {θ ε : ℝ}

theorem log_price (d : Tendsto D atTop atTop) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
    |adjust (D X) X * jackpot X / log X - (Soft.twins X).card| ≤ ε * (Soft.twins X).card := by
  filter_upwards [eventually_gt_atTop 1,
      (adjust_limit d).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)),
      (adjust_limit d).eventually (lt_mem_nhds zero_lt_one),
      (adjust_upper d).eventually (gt_mem_nhds (show 1 < 1+ε by linarith))]
    with X x a p b
  have v := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  obtain ⟨s,h⟩ := compare x
  have l := mul_le_mul_of_nonneg_right a.le (Nat.cast_nonneg (α := ℝ) (Soft.twins X).card)
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · refine le_trans (by linarith only [l] : _ ≤ adjust (D X) X * (Soft.twins X).card) ?_
    rw [le_div_iff₀ v]
    linarith only [mul_le_mul_of_nonneg_left s p.le]
  have g := mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α := ℝ) (Soft.twins X).card)
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ v] at g
  rw [div_le_iff₀ v]
  linarith only [mul_le_mul_of_nonneg_left h p.le,g]

theorem removed (t : 0 ≤ θ) (s : θ < 1/2)
    (d : Tendsto D atTop atTop) (u : ∀ᶠ X : ℕ in atTop, (D X:ℝ) ≤ (X:ℝ)^θ)
    (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
    (log X)^j * |(1-share (D X) X)*forecast X - adjust (D X) X * jackpot X / log X|
      ≤ ε * forecast X := by
  filter_upwards [margin t s j e,d.eventually (eventually_gt_atTop 1),u,
    verified, eventually_gt_atTop 1, log_top.eventually (eventually_ge_atTop 2),
    (adjust_limit d).eventually (lt_mem_nhds zero_lt_one),
    (adjust_limit d).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
    with X g i a w x l p b
  have v := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have r : adjust (D X) X / log X ≤ 1 :=
    (div_le_one v).mpr (b.le.trans l)
  rw [normalization x i w,←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos p,abs_of_pos v]
  refine le_trans ?_ (g _ (by omega) a)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg v.le _)
  rw [mul_comm, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) r

/-- The percentage not spent on the long sum gives the twin count in
units of forecast, with relative slack plus any fixed inverse-log loss. -/
theorem accuracy (t : 0 ≤ θ) (s : θ < 1/2)
    (d : Tendsto D atTop atTop) (u : ∀ᶠ X : ℕ in atTop, (D X:ℝ) ≤ (X:ℝ)^θ)
    (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
    (log X)^j * |(1-share (D X) X)*forecast X - (Soft.twins X).card|
      ≤ ε * ((log X)^j * (Soft.twins X).card + forecast X) := by
  filter_upwards [removed t s d u j e,log_price d e] with X a b
  have w := pow_nonneg (Real.log_natCast_nonneg X) j
  have c := abs_sub_le ((1-share (D X) X)*forecast X)
    (adjust (D X) X * jackpot X / log X) (Soft.twins X).card
  linarith only [a,mul_le_mul_of_nonneg_left b w,mul_le_mul_of_nonneg_left c w]


end
end GapTwo.Mirror
