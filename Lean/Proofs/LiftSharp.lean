module
public import LiftForecast

@[expose] public section


/-! At rate at most one half the first nonzero deduction is the largest.
No bound on the multiplicity of a later term is used. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
noncomputable section

def tri : ℕ → ℕ
  | 0 => 0
  | m+1 => tri m + (m+1)

theorem triangle (m : ℕ) : 2*tri m = m*(m+1) := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [tri]
    linarith only [ih]

theorem shift (m j : ℕ) : residual (m+1) (j+1) =
    (1 - 1/2^j)*residual m j := by
  induction m with
  | zero =>
    simp only [residual,pow_succ,pow_zero]
    ring
  | succ m ih =>
    rw [residual,ih,residual,pow_succ (2:ℝ) (m+1),pow_succ (2:ℝ) j]
    ring

theorem lead (m : ℕ) : residual m (m+1) * 2^tri m = gain m := by
  induction m with
  | zero => simp [residual,gain,tri]
  | succ m ih =>
    rw [shift,tri,pow_add,gain,←ih]
    field_simp
    ring

theorem step_ratio {m j : ℕ} (l : m < j) : residual m (j+1) ≤ 2 * residual m j := by
  have g : 0 < j := by omega
  have p : (2:ℝ)^m * 2 ≤ 2^j := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) l
  have a : 1/2 ≤ (1:ℝ)-2^(m+1)/2^(j+1) := by
    have v : (2:ℝ)^(m+1)/2^(j+1) ≤ 1/2 := by
      rw [pow_succ,pow_succ,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [p]
    linarith only [v]
  have t := shift m j
  rw [residual] at t
  have b := mul_le_mul_of_nonneg_right a (unit m (by omega : 0 < j+1)).1
  have c := mul_le_of_le_one_left (unit m g).1
    (sub_le_self (1:ℝ) (by positivity : 0 ≤ 1/(2:ℝ)^j))
  linarith only [t,b,c]

theorem largest {m j : ℕ} (p : 0 < j) {t : ℝ} (u : 0 ≤ t) (b : t ≤ 1/2) :
    residual m j * t^j ≤ residual m (m+1) * t^(m+1) := by
  rcases le_or_gt j m with l|l
  · rw [zero_after p l,zero_mul]
    exact mul_nonneg (unit m (Nat.succ_pos _)).1 (pow_nonneg u _)
  clear p
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine le_trans ?_ ih
    rw [pow_succ]
    have z := (unit m (by omega : 0 < n)).1
    have v := mul_le_mul (step_ratio h) b u (by positivity)
    rw [←mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [v]) (pow_nonneg u _)

#print axioms lead
#print axioms largest
end
end GapTwo.Lift
