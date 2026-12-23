module
public import WheelAllCutoffs

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def goal := envelope ∅ 0.155

theorem align (m : ℕ) : (∏ p ∈ take m, atom p) = prefixP m := by
  refine prod_subset (filter_subset _ _) ?_
  intro p h hn
  exact ite_eq_right (show ¬(7 < p ∧ Nat.Prime p) from fun a => hn (mem_filter.mpr ⟨h,a⟩))

theorem uniform_error (b : goal) (v : ℝ) :
    |G v uniform - normal*((v+eta)/4)| ≤ 0.23839 * √(1/z v) := by
  have main : A - log (1/z v) = (v+eta)/4 := by
    rw [one_div,Real.log_inv,z,Real.log_mul (by norm_num) (exp_pos _).ne',log_exp]
    unfold eta A
    ring
  have limit := (at_z v).sub (normal_limit.mul_const ((v+eta)/4))
  apply le_of_tendsto limit.abs
  filter_upwards with m
  have h := single b _ (okt m) (one_div_pos.mpr (zp v))
  rw [res,main,align] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change 0.155 * P m ≤ 0.23839
  linarith only [at_most m]

theorem rate (v : ℝ) :
    0.23839 * √(1/z v) ≤ normal * (edge * exp (-(v-V)/8)) := by
  have e : 226.8 ≤ exp (V/8) := by
    have l : 1.97 ≤ exp (V/64) := by
      unfold V
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      norm_num [sum_range_succ,Nat.factorial]
    have H := pow_le_pow_left₀ (by norm_num) l 8
    rw [←Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(V/64)=V/8 by push_cast;ring] at H
    exact le_trans (by norm_num) H
  have em : 0.23668 ≤ normal := le_trans (by norm_num [minB,C,delta]) normalization
  have small : √(1/z v) ≤ 2.042*exp (-v/8) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq (exp _),← exp_add, show -v/8 + -v/8 = -(v/4) from by ring,exp_neg,z]
    field_simp
    norm_num
  calc
    _ ≤ 0.23839 * (2.042 * exp (-v/8)) := by gcongr
    _ ≤ 0.23668 * (edge * (exp (-v/8) * 226.8)) := by
      unfold edge
      linarith only [exp_pos (-v/8)]
    _ ≤ normal * (edge * (exp (-v/8) * exp (V/8))) := by unfold edge; gcongr
    _ = _ := by rw [← exp_add, show -v/8 + V/8 = -(v-V)/8 from by ring]

theorem scale_both (b : goal) (v : ℝ) :
    |G v uniform / normal - (v+eta)/4| ≤ edge*exp (-(v-V)/8) := by
  have e := (uniform_error b v).trans (rate v)
  rw [show G v uniform / normal - (v+eta)/4 =
      (G v uniform - normal*((v+eta)/4))/normal from by have := normal_pos; field_simp,
    abs_div,abs_of_pos normal_pos,div_le_iff₀ normal_pos,mul_comm _ normal]
  exact e

theorem lower (b : goal) : Lower normal := by
  intro v _
  linarith only [(abs_le.mp (scale_both b v)).1]

theorem upper (b : goal) : Upper normal := by
  intro t _
  have s := (abs_le.mp (scale_both b (V+t-4*log 2))).2
  have ha : exp (-((V+t-4*log 2)-V)/8) = exp (-t/8)*√2 := by
    rw [show -((V+t-4*log 2)-V)/8 = -t/8 + log 2/2 from by ring,exp_add]
    congr 1
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [sq,←exp_add,add_halves,exp_log (by norm_num),Real.sq_sqrt (by norm_num)]
  rw [ha] at s
  have r2 : √2 ≤ (1.5:ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have h := mul_le_mul_of_nonneg_left r2 (exp_pos (-t/8)).le
  unfold edge at s
  unfold r
  linarith only [s,h,exp_pos (-t/8)]

#print axioms lower
#print axioms upper

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
