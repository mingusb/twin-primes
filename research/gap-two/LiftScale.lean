import LiftInterval

/-! A single threshold in X suffices for every odd order, even if
the order is chosen after the interval. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

theorem comparison {r q : ℝ} (u : 0 ≤ r) (h : 1 ≤ q) (m X : ℕ) :
    q^(m+1) * debt m r X ≤ Soft.mass (q*r) X := by
  have p := zero_lt_one.trans_le h
  rw [debt,Finset.mul_sum,Soft.mass,Tail.total]
  apply sum_le_sum
  intro i _
  split
  · rw [mul_zero];positivity
  next e =>
    rcases le_or_gt (cardFactors (i+2)-1) m with l|l
    · rw [zero_after (index e) l,zero_mul,mul_zero];positivity
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ h l)
      (mul_le_of_le_one_left (pow_nonneg u _) (unit m (index e)).2)
      (mul_nonneg (unit m (index e)).1 (pow_nonneg u _)) (by positivity)

def denom (m : ℕ) : ℝ := 2^(m+1) * gain m

theorem size_pos {X : ℕ} (h : 1 < X) : 0 < Sharp.size X := by
  have l := Real.log_pos (by exact_mod_cast h : 1 < (X:ℝ))
  unfold Sharp.size
  positivity

theorem scale_bound : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
      15.23 * Sharp.size X / denom (2*d+1) := by
  filter_upwards [rate_small,Tilt.critical zero_le_one (by norm_num : (0:ℝ)<0.001),
    eventually_gt_atTop 1] with X l g x
  intro d
  have a := comparison l.1.le (by norm_num : (1:ℝ) ≤ 2) (2*d+1) X
  rw [show 2*ratioRate X = 1/Drift.scale X by unfold ratioRate;ring] at a
  have b := zero_lt_one.trans_le (gain_ge (2*d+1))
  have t : 5.6014 * exp 1 + 0.001 ≤ 15.23 := by linarith only [Real.exp_one_lt_d9]
  rw [difference,denom,←div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr (a.trans
    (g.trans (mul_le_mul_of_nonneg_right t (size_pos x).le)))) b.le

theorem tends : Tendsto (fun d : ℕ => 15.23 / denom (2*d+1)) atTop (nhds 0) := by
  have v : Tendsto denom atTop atTop := by
    apply tendsto_atTop_mono (fun m => show (2:ℝ)^m ≤ denom m from
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_succ m)).trans
        (le_mul_of_one_le_right (by positivity) (gain_ge _)))
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have f : Tendsto (fun d : ℕ => 2*d+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  exact tendsto_const_nhds.div_atTop (v.comp f)

theorem any_precision {ε : ℝ} (e : 0 < ε) :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i ≥ d,
    ((Soft.twins X).card:ℝ) - ε * Sharp.size X < estimate (2*i+1) (ratioRate X) X := by
  obtain ⟨k,t⟩ := eventually_atTop.mp (tends.eventually (gt_mem_nhds e))
  refine ⟨k,?_⟩
  filter_upwards [scale_bound,eventually_gt_atTop 1] with X h x
  intro i y
  have a := mul_lt_mul_of_pos_right (t i y) (size_pos x)
  rw [div_mul_eq_mul_div] at a
  linarith only [a,h i]

#print axioms comparison
#print axioms scale_bound
#print axioms any_precision
end
end GapTwo.Lift
