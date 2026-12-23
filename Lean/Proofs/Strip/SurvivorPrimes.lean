module
public import Strip.SurvivorScale

@[expose] public section


/-! The dyadic PNT in the normalization of the calculator, from the
principal error theorem used in Strip.Primes. -/
namespace Strip.Survivor.Ordinary
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Finset Real Filter Classical Wu2004MeanValue
open scoped Topology
noncomputable section

variable {η y : ℝ}

theorem integral_lower (p : 2 ≤ y) :
    y/log (2*y) ≤ wuLi (2*y) - wuLi y := by
  have u : y ≤ 2*y := by linarith
  have h := liuLogarithmicIntegrand_intervalIntegrable_of_two_le p u
  have t := liuLogarithmicIntegrand_intervalIntegrable p
  unfold wuLi liuLogarithmicIntegral
  rw [←intervalIntegral.integral_add_adjacent_intervals t h,add_sub_add_left_eq_sub,
    add_sub_cancel_left]
  calc
    _ = ∫ _x in y..2*y, 1/log (2*y) := by rw [intervalIntegral.integral_const,smul_eq_mul];ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on u intervalIntegrable_const h
      intro z hz
      exact div_le_div₀ zero_le_one le_rfl (Real.log_pos (by linarith [hz.1]))
        (Real.log_le_log (by linarith [hz.1]) hz.2)

theorem lower_band (p : 0 < η) (q : 2 ≤ y)
    (e : |principalError y| ≤ η*y/log y) (f : |principalError (2*y)| ≤ η*(2*y)/log (2*y)) :
    y/log (2*y) - 3*η*(y/log y) ≤ realPrimeCount (2*y) - realPrimeCount y := by
  have l := Real.log_pos (by linarith : 1 < y)
  have a : 0 < y := by linarith
  have b := f.trans (div_le_div₀ (by positivity) le_rfl l
    (Real.log_le_log a (by linarith : y ≤ 2*y)))
  have r := (abs_le.mp e).2
  have s := (abs_le.mp b).1
  unfold Wu2004MeanValue.principalError at r s
  rw [show 3*η*(y/log y) = η*y/log y + η*(2*y)/log y by ring]
  linarith only [integral_lower q,r,s]

theorem log_twice :
    Tendsto (fun X : ℕ => log X / log (2*(X:ℝ))) atTop (𝓝 1) := by
  have a := ((tendsto_const_nhds (x:=log 2)).div_atTop logX).add_const 1
  rw [zero_add] at a
  have b := a.inv₀ one_ne_zero
  rw [inv_one] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 1] with X h
  have l := Real.log_pos (by exact_mod_cast h : 1 < (X:ℝ))
  rw [Real.log_mul (by norm_num) (by positivity),←div_self l.ne',←add_div,inv_div]

theorem band_limit :
    Tendsto (fun X : ℕ => ((primes X).card:ℝ) * log X / X) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let η := ε/6
  have h : 0 < η := by unfold η; positivity
  obtain ⟨M,b⟩ := eventually_atTop.mp (Strip.relative_error h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M),
    eventually_ge_atTop 2,log_twice.eventually (lt_mem_nhds
      (by linarith : 1-η < (1:ℝ)))] with X x hx hr
  have p : (2:ℝ) ≤ X := by exact_mod_cast hx
  have q : 0 < (X:ℝ) := by linarith
  have l := Real.log_pos (by linarith : 1 < (X:ℝ))
  have u : (X:ℝ) ≤ 2*(X:ℝ) := by linarith
  have d := Strip.difference h p le_rfl u (by ring) (by linarith)
    (b _ x) (b _ (x.trans u))
  have c := lower_band h p (b _ x) (b _ (x.trans u))
  have id : ((primes X).card:ℝ) = realPrimeCount (2*(X:ℝ)) - realPrimeCount X := by
    rw [←show (↑(2*X:ℕ):ℝ) = 2*(X:ℝ) by push_cast;rfl,realPrimeCount,
      realPrimeCount,Nat.floor_natCast,Nat.floor_natCast]
    have f := prefix_diff (fun n => if n.Prime then (1:ℝ) else 0)
      (show X ≤ 2*X by omega)
    rw [sum_boole] at f
    exact f
  rw [←id] at c d
  have upper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right d l.le) q.le
  have lower := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c l.le) q.le
  rw [mul_assoc,div_mul_cancel₀ _ l.ne',mul_div_cancel_right₀ _ q.ne'] at upper
  rw [sub_mul,sub_div,mul_assoc,div_mul_cancel₀ _ l.ne',
    mul_div_cancel_right₀ _ q.ne',div_mul_eq_mul_div,div_right_comm,
    mul_div_cancel_left₀ _ q.ne'] at lower
  rw [Real.dist_eq,abs_lt]
  change 1-η < log X / log (2*(X:ℝ)) at hr
  unfold η at *
  constructor <;> linarith only [upper,lower,hr,e]

#print axioms band_limit
end
end Strip.Survivor.Ordinary
