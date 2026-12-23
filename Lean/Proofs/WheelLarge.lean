module
public import WheelTiny

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

open Calculator.PatternMass

private theorem bracket {x a b : ℚ} {n : ℕ} (hx : 1 ≤ x)
    (l : a ≤ low n x) (u : hi n x ≤ b) :
    (a:ℝ) ≤ log (x:ℝ) ∧ log (x:ℝ) ≤ (b:ℝ) := by
  have z := ledger n hx
  exact ⟨(Rat.cast_le.mpr l).trans z.2.1,z.2.2.trans (Rat.cast_le.mpr u)⟩

theorem A_bounds : (0.4500871225 ≤ D*A ∧ D*A ≤ 0.4500871226) ∧
    (1.6 ≤ log 5 ∧ log 5 ≤ 1.61) ∧ log 11 ≤ 2.4 := by
  have a := bracket (x:=2) (a:=0.693147180559) (b:=0.693147180561) (n:=14)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have b := bracket (x:=3/2) (a:=0.405465108108) (b:=0.405465108109) (n:=10)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have c := bracket (x:=5/4) (a:=0.223143551314) (b:=0.223143551315) (n:=8)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have d := bracket (x:=8/7) (a:=0.133531392624) (b:=0.133531392625) (n:=7)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have f := bracket (x:=11/8) (a:=0.31845373) (b:=0.31845374) (n:=6)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at a b c d f
  have h3 : log 3 = log (3/2)+log 2 := by rw [log_div (by norm_num) (by norm_num)]; ring
  have h5 : log 5 = log (5/4)+2*log 2 := by
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have h7 : log 7 = 3*log 2-log (8/7) := by
    rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
  have h11 : log 11 = log (11/8)+3*log 2 := by
    rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
  unfold A D
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith only [a,b,c,d,f,h3,h5,h7,h11]

theorem harmonic_est {x : ℝ} (hx : 0 < x) :
    0 ≤ hsum 210 x ∧ hsum 210 x ≤ 1/(exp x-1) := by
  have k := hsums 210 hx
  refine ⟨tsum_nonneg (fun i => (range_bound 210 x i).1),?_⟩
  rw [←hasSum_nat_add_iff' 1,Finset.sum_range_one,
      show harmonic 210 x 0 = 0 by simp [harmonic],sub_zero] at k
  have y := hasSum_geometric_of_lt_one (exp_pos (-x)).le (exp_lt_one_iff.mpr (by linarith))
  have j : exp (-x)*(1-exp (-x))⁻¹ = 1/(exp x-1) := by
    rw [exp_neg]
    have p := exp_pos x
    have e := sub_pos.mpr (one_lt_exp_iff.mpr hx)
    rw [show 1-(exp x)⁻¹=(exp x-1)/exp x by field_simp,inv_div]
    field_simp
  rw [←j]
  refine hasSum_le (fun n => (range_bound 210 x (n+1)).2.trans_eq ?_) k (y.mul_left _)
  rw [neg_mul,←mul_neg,exp_nat_mul,pow_succ,mul_comm]

theorem far {y : ℝ} (hy : 5 ≤ y) :
    |res ∅ (y^2)| ≤ 0.48 * (log y-1) := by
  have hy0 : 0 < y := by linarith
  have h25 : 25 ≤ y^2 := by nlinarith
  have big : (1001:ℝ) ≤ exp (y^2) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h25)
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have small : hsum 210 (y^2) ≤ 0.001 := by
    refine (harmonic_est (by positivity : 0 < y^2)).2.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < exp (y^2)-1)]
    linarith
  have h := A_bounds.1
  have w := A_bounds.2.1.1.trans (Real.log_le_log (by norm_num) hy)
  rw [empty_res,Real.log_pow,abs_le]
  unfold D at h ⊢
  push_cast
  constructor <;> linarith only [w,h,small,(harmonic_est (by positivity : 0 < y^2)).1]



end Wheel

end
end PrimeWindows.Brun.Pole.Gu
