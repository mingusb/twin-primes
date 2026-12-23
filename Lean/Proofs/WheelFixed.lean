module
public import WheelLarge
public import WheelGridCode

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

namespace Grid

def val (i : ℕ) : ℝ := i/(B:ℝ)
theorem b0 : 0 < (B:ℝ) := by norm_num [B]
theorem vp (i : ℕ) : 0 ≤ val i := div_nonneg (by positivity) b0.le
theorem vadd (i j : ℕ) : val (i+j) = val i + val j := by rw [val,Nat.cast_add,add_div];rfl

theorem fst_bound (u v : ℕ) (hv : 0 < v) :
    ((u/v:ℕ):ℝ) ≤ (u:ℝ)/v ∧ (u:ℝ)/v ≤ ((u/v + 1:ℕ):ℝ) := by
  have h : 0 < (v:ℝ) := by positivity
  rw [le_div_iff₀ h,div_le_iff₀' h]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u v,
    by exact_mod_cast (Nat.lt_mul_div_succ u hv).le⟩

theorem mul_scale (i j : ℕ) :
    val (i*j/B) ≤ val i*val j ∧ val i*val j ≤ val (i*j/B+1) := by
  have h := fst_bound (i*j) B (by decide)
  rw [Nat.cast_mul] at h
  have bh := b0
  unfold val
  rw [le_div_iff₀ bh] at h
  constructor
  · rw [div_mul_div_comm,div_le_div_iff₀ bh (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.1 bh.le]
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) bh]
  have t := (div_le_iff₀ bh).mp h.2
  linarith only [mul_le_mul_of_nonneg_right t bh.le]

theorem div_scale (i j : ℕ) (j0 : 0 < j) :
    val (B*i/j) ≤ val i/val j ∧ val i/val j ≤ val (B*i/j+1) := by
  have a := fst_bound (B*i) j j0
  have bh := b0
  have jh : 0 < (j:ℝ) := by positivity
  rw [Nat.cast_mul,le_div_iff₀ jh,div_le_iff₀ jh] at a
  unfold val
  rw [div_div_div_cancel_right₀ bh.ne',div_le_div_iff₀ bh jh,div_le_div_iff₀ jh bh]
  constructor <;> linarith

theorem down_ok {a : ℕ} {x : ℝ} (h : val a ≤ exp x) (n : ℕ) :
    val (down a n) ≤ exp ((2:ℝ)^n*x) := by
  induction n with
  | zero => simpa [down] using h
  | succ n ih =>
    rw [down,pow_succ,mul_right_comm,mul_two,exp_add]
    exact (mul_scale ..).1.trans (mul_self_le_mul_self (vp _) ih)

theorem up_ok {a : ℕ} {x : ℝ} (h : exp x ≤ val a) (n : ℕ) :
    exp ((2:ℝ)^n*x) ≤ val (up a n) := by
  induction n with
  | zero => simpa [up] using h
  | succ n ih =>
    rw [up,pow_succ,mul_right_comm,mul_two,exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le ih).trans (mul_scale ..).2

end Grid

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
