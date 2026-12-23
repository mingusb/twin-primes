import QuarticThird

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {a : ℕ → ℝ} {B δ : ℝ}

def exponent (δ a : ℝ) : ℝ := 1/2 - δ*a/10

theorem exponent_range {t : ℝ} (p : 0 < t) (u : t ≤ 1) (d : 0 < δ) (l : δ ≤ 1/100) :
    0.49 ≤ exponent δ t ∧ exponent δ t ≤ 1/2 := by
  unfold exponent
  constructor <;> linarith only [mul_pos d p,mul_le_of_le_one_right d.le u,l]

theorem absorb_log (m : Motion a) (d : 0 < δ) (b : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop,
      log (Strip.scale X:ℝ)^B ≤ (Strip.scale X:ℝ)^(δ*a X/10) := by
  filter_upwards [m.small,m.wide.eventually (eventually_ge_atTop ((20*B/δ)^2)),
    eventually_gt_atTop 1] with X u v x
  obtain ⟨p,h⟩ := u
  have t : 1 < (X:ℝ) := Nat.one_lt_cast.mpr x
  have r : (X:ℝ) ≤ Strip.scale X :=
    Nat.cast_le.mpr (show X ≤ Strip.scale X by unfold Strip.scale;omega)
  have g := Real.log_le_log (lt_trans zero_lt_one t) r
  have q := Real.log_pos (t.trans_le r)
  have j : 20*B/δ ≤ a X * √(log (Strip.scale X)) := by
    have w : (20*B/δ)^2 ≤ (a X * √(log (Strip.scale X)))^2 := by
      rw [mul_pow,Real.sq_sqrt q.le]
      exact v.trans (mul_le_mul (show a X^3 ≤ a X^2 by rw [pow_succ];exact mul_le_of_le_one_right (sq_nonneg (a X)) h) g (Real.log_pos t).le (sq_nonneg _))
    exact le_of_sq_le_sq w (by positivity)
  have z := mul_le_mul_of_nonneg_right ((div_le_iff₀ d).mp j) (Real.sqrt_nonneg (log (Strip.scale X)))
  have k := Real.log_le_rpow_div q.le (by norm_num : (0:ℝ) < 1/2)
  rw [←Real.sqrt_eq_rpow] at k
  have sp : 0 < (Strip.scale X:ℝ) := lt_trans zero_lt_one (t.trans_le r)
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow q,Real.log_rpow sp]
  linarith only [z,mul_le_mul_of_nonneg_left k b,congrArg (fun e : ℝ => δ*a X*e)
    (Real.sq_sqrt q.le)]

theorem cap (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) (b : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n < height X (exponent δ (a X)) →
      n ≤ X ∧ n ≤ panModulusCutoff (Strip.scale X) B := by
  filter_upwards [m.small,absorb_log m d b,eventually_gt_atTop 1] with X u k x n v
  have p : 1 < (X:ℝ) := Nat.one_lt_cast.mpr x
  have r : (X:ℝ) ≤ Strip.scale X :=
    Nat.cast_le.mpr (show X ≤ Strip.scale X by unfold Strip.scale;omega)
  have j := Real.log_pos (p.trans_le r)
  have y := lt_trans zero_lt_one (p.trans_le r)
  have z : (n:ℝ) ≤ (X:ℝ)^(exponent δ (a X)) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ v)).trans (Nat.floor_le (by positivity))
  obtain ⟨f,g⟩ := exponent_range u.1 u.2 d l
  refine ⟨Nat.cast_le.mp (z.trans (rpow_le_self_of_one_le p.le (by linarith))), Nat.le_floor ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (z.trans (Real.rpow_le_rpow (by positivity) r (by linarith))) k
    (by positivity) (by positivity)).trans_eq (by rw [←Real.rpow_add y,exponent,sub_add_cancel])

#print axioms exponent_range
#print axioms absorb_log
#print axioms cap
end
end GapTwo.Slide
