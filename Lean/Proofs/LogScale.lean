module
public import FactorLoad

@[expose] public section


/-! Numerical choices for the prime weights. Here Y = log N,
u = log Y, v = log u. All logs in this part are natural logarithms. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

structure Budget (u q : ℝ) : Prop where
  high : 4096 ≤ u
  positive : 0 < q
  narrow : q ≤ 1/8
  small : q*exp (u*q/2) ≤ 1/1024
  price : exp (u*q) ≤ u*(u*q)/1024
  tiny : exp 1024 ≤ u/1024
  space : 64*(u*q)^2 ≤ u
  depth : 1 ≤ u*q

theorem reserve {v : ℝ} (h : 2048 ≤ v) : 65536*v^3 ≤ exp v := by
  have vp : 0 < v := by linarith
  calc
    _ ≤ (v/8)^8 := by
      have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 2048) h 5) (pow_nonneg vp.le 3)
      linarith only [s,pow_nonneg vp.le 3]
    _ ≤ exp (v/8)^8 := pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp (v/8)]) _
    _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf

theorem plan {u v z : ℝ} (hv : 4096 ≤ v) (vu : exp v = u)
    (low : v ≤ z) (high : z ≤ 2*v) (price : exp z ≤ u*z/1024) :
    Budget u (z/u) := by
  have vp : (1:ℝ) ≤ v := by linarith
  have vz : (1:ℝ) ≤ z := vp.trans low
  have vp0 : 0 ≤ v := by linarith
  have zp : 0 < z := by linarith
  have r : 65536*v^3 ≤ u := (reserve (by linarith : 2048 ≤ v)).trans_eq vu
  have b := pow_le_pow_right₀ vp (by decide : 2 ≤ 3)
  have c := pow_le_pow_right₀ vp (by decide : 1 ≤ 3)
  rw [pow_one] at c
  have hu : 4096 ≤ u := by linarith
  have up : 0 < u := by linarith
  have eq : u*(z/u) = z := mul_div_cancel₀ _ up.ne'
  constructor
  · exact hu
  · positivity
  · apply (div_le_iff₀ up).mpr
    linarith
  · rw [eq]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(z/2) = z by push_cast; ring]
    apply (mul_le_mul_of_nonneg_left price (sq_nonneg (z/u))).trans
    field_simp
    have p := pow_le_pow_left₀ zp.le high 3
    linarith
  · rw [eq]; exact price
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1024),← vu]
    calc
      _ ≤ exp 1024 * exp (v-1024) := mul_le_mul_of_nonneg_left
        (by linarith only [hv, add_one_le_exp (v-1024)]) (by positivity)
      _ = _ := by rw [← exp_add]; ring_nf
  · rw [eq]
    have p := pow_le_pow_left₀ zp.le high 2
    linarith
  · rw [eq]; exact vz

theorem standard {v : ℝ} (hv : 4096 ≤ v) :
    Budget (exp v) ((v+1)/exp v) := by
  apply plan hv rfl (by linarith) (by linarith)
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left
    (show exp 1 ≤ (v+1)/1024 by linarith [exp_one_lt_three]) (exp_pos v).le]

theorem refined {v : ℝ} (hv : 4096 ≤ v) (h : 12 ≤ log v) :
    Budget (exp v) ((v+log v-12)/exp v) := by
  have p : 0 < v := by linarith
  apply plan hv rfl (by linarith) (by linarith [log_le_sub_one_of_pos p])
  rw [exp_sub,exp_add,exp_log p]
  have big : 1024 ≤ exp 12 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) 12
    rw [← exp_nat_mul] at H
    push_cast at H
    rw [mul_one] at H
    linarith only [H]
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ exp v * v)
    (by norm_num : (0:ℝ) < 1024) big).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : v ≤ v+log v-12) (exp_pos v).le) (by norm_num))

end
end SingleBase.Pom
