module
public import OrderCeiling

@[expose] public section


/-! Make the constants in the order calculation explicit. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open SieveKit ShiftTransfer

theorem overhead {u q : ℝ} (b : Budget u q) :
    1000*(exp u)^2 * exp (toll u q) < exp (exp u * (-q/2 + 1/(4*u))) := by
  have h := b.high
  have up : 0 < u := by linarith
  have y : 1000+2*u ≤ exp u/(8*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have s := reserve (v:=u) (by linarith)
    have a := pow_le_pow_right₀ (show 1 ≤ u by linarith) (by decide : 2 ≤ 3)
    nlinarith only [s,a,mul_nonneg up.le (sub_nonneg.mpr h),up]
  have d : 2*q^2 ≤ 1/(32*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ up
    linarith only [b.space]
  have e : 1000 < exp 1000 := by linarith only [add_one_le_exp (1000:ℝ)]
  rw [sq (exp u), ← exp_add]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e (exp_pos (u+u)))
    (exp_pos (toll u q)))
  rw [← exp_add,←exp_add,exp_le_exp, toll]
  have w := mul_le_mul_of_nonneg_left d (exp_pos u).le
  have r : exp u/(8*u) + exp u/(32*u) + exp u/(16*u) ≤ exp u/(4*u) := by
    field_simp
    linarith only [exp_pos u]
  rw [← mul_div_assoc,mul_one] at w
  rw [mul_add (exp u) (-q/2) (1/(4*u)), mul_one_div]
  linarith only [y,r,w]

def ceiling (N : ℕ) (z : ℝ) :=
  (N:ℝ) ^ (1-z/(2*log (log N)))

theorem savings {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ bitRange N) {u q : ℝ}
    (b : Budget u q) (eq : (N:ℝ) = exp (exp u)) :
    50*((rejects A N).card:ℝ) < ceiling N (u*q-1/2) := by
  have up : 0 < u := by linarith [b.high]
  have np : 0 < (N:ℝ) := by rw [eq]; exact exp_pos _
  have a := collect ha an b eq
  have high : 50*((rejects A N).card:ℝ) ≤ (N:ℝ)*(1000*(exp u)^2 * exp (toll u q)) := by
    linarith only [a,show 0 ≤ (N:ℝ)*(exp u)^2*exp (toll u q) by positivity]
  apply high.trans_lt
  apply (mul_lt_mul_of_pos_left (overhead b) np).trans_eq
  rw [ceiling,eq, rpow_def_of_pos (exp_pos _),log_exp,log_exp,← exp_add]
  congr 1
  field_simp
  ring

end
end SingleBase.Pom
