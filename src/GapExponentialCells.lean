import GapAreaCells
import GapTilt

/-! The empty-list term in the one-coordinate estimate. Scaling by a
puts the endpoints at consecutive multiples of 1/25 in the exponential. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def endpoint (a j : ℕ) : ℝ := (j:ℝ)*a/375
def damping (a : ℕ) (x : ℝ) := exp ((-15/(a:ℝ))*x)
def weightAt (j : ℕ) := exp (-(j:ℝ)/25)
def decayCurve (p : Cubic) (a : ℕ) (x : ℝ) := curve p x * damping a x

theorem weight_pos (j : ℕ) : 0 < weightAt j := exp_pos _

theorem one_step (j : ℕ) :
    weightAt (j+1) = weightAt j * exp (-(1/25)) := by
  unfold weightAt
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem rounding {q j : ℕ} (h : weightAt j * Q ≤ (q:ℝ)) :
    weightAt (j+1) * Q ≤ (decay q:ℝ) ∧
    (weightAt j - weightAt (j+1)) * Q ≤ (cell q:ℝ) := by
  have pos : (0:ℝ) < Q := by norm_num [Q]
  have round {x : ℝ} {k : ℕ} (l : 0 ≤ x) (b : x ≤ k / (Q:ℝ)) :
      weightAt j * Q * x ≤ (up (q*k) Q:ℝ) := by
    have c := up_cast (q*k) Q (by decide)
    rw [Nat.cast_mul] at c
    apply (mul_le_mul h b l (Nat.cast_nonneg _)).trans
    rw [←mul_div_assoc]
    exact (div_le_iff₀ pos).mpr c
  have a : exp (-(1/25)) ≤ ((960789439152326:ℕ):ℝ)/(Q:ℝ) := by
    convert geometric.1 using 1; norm_num [Q]
  have b : 1-exp (-(1/25)) ≤ ((39210560847679:ℕ):ℝ)/(Q:ℝ) := by
    convert geometric.2 using 1; norm_num [Q]
  have p := round (exp_pos _).le a
  have s := round (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))) b
  rw [one_step]
  unfold decay cell
  constructor <;> linarith only [p,s]

theorem left_value {a : ℕ} (ha : 0 < a) (j : ℕ) :
    damping a (endpoint a j) = weightAt j := by
  unfold damping endpoint weightAt
  congr 1
  have h : (0:ℝ) < a := by exact_mod_cast ha
  field_simp
  ring

theorem decays {a : ℕ} (ha : 0 < a) (x y : ℝ) :
    15*(∫ t in x..y, damping a t) = a*(damping a x - damping a y) := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  unfold damping
  rw [intervalIntegral.integral_comp_mul_left Real.exp (by positivity : (-15:ℝ)/a ≠ 0),
    integral_exp,smul_eq_mul]
  field_simp
  ring

theorem decay_finite {a : ℕ} {x y : ℝ} (p : Cubic) (l : 0 ≤ x) (r : x ≤ y) :
    IntervalIntegrable (decayCurve p a) volume x y := by
  have c : Continuous (damping a) := by unfold damping; fun_prop
  exact (on_range p l r).mul_continuousOn c.continuousOn

theorem from_left {a : ℕ} (ha : 0 < a) (p : Cubic) {x y b : ℝ} (l : 0 ≤ x) (r : x ≤ y)
    (cap : ∀ t ∈ Icc x y, curve p t ≤ b) :
    15*(∫ t in x..y, decayCurve p a t) ≤ b*a*(damping a x - damping a y) := by
  have c : Continuous (fun t => b*damping a t) := by unfold damping; fun_prop
  have s := intervalIntegral.integral_mono_on r (decay_finite (a := a) p l r)
    (c.intervalIntegrable _ _) (fun t ht =>
      mul_le_mul_of_nonneg_right (cap t ht) (exp_pos _).le)
  rw [intervalIntegral.integral_const_mul] at s
  linarith only [s,congrArg (b * ·) (decays ha x y)]

#print axioms rounding
#print axioms decays
#print axioms from_left

end
end PrimeWindows.Gap.Renewal
