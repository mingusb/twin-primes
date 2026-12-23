module
public import MirrorAccuracy

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem transfer {u v m a b e : ℝ} (p : 0 < m) (f : 0 < e) (h : e < 1)
    (w : e * (|a| + |b| + 1) < a - b)
    (r : |u - v| ≤ e * (v+m)) :
    (a*m ≤ u → b*m < v) ∧ (a*m ≤ v → b*m < u) := by
  have l : e*(b+1) < a-b := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg a,le_abs_self b]) f.le) w
  have t : e*(a+1) < a-b := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg b,le_abs_self a]) f.le) w
  obtain ⟨g,k⟩ := abs_le.mp r
  constructor
  · intro i
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+e by linarith)
    linarith only [i,k,mul_lt_mul_of_pos_right l p]
  · intro i
    linarith only [g,mul_lt_mul_of_pos_right t p,mul_le_mul_of_nonneg_left i
      (sub_nonneg.mpr h.le)]

variable {θ : ℝ} {D : ℕ → ℕ}

theorem conversion (t : 0 ≤ θ) (s : θ < 1/2)
    (d : Tendsto D atTop atTop) (u : ∀ᶠ X : ℕ in atTop, (D X:ℝ) ≤ (X:ℝ)^θ)
    (j : ℕ) {a b : ℝ} (h : b < a) :
    ∀ᶠ X : ℕ in atTop,
    (a ≤ (log X)^j * (1-share (D X) X) → b*forecast X < (log X)^j * (Soft.twins X).card) ∧
    (a*forecast X ≤ (log X)^j * (Soft.twins X).card → b < (log X)^j * (1-share (D X) X)) := by
  let e := min (1:ℝ) ((a-b)/(|a|+|b|+1)) / 2
  have k : 0 < (a-b)/(|a|+|b|+1) := div_pos (by linarith) (by positivity)
  have p : 0 < e := by unfold e;positivity
  have v : e < 1 := lt_of_lt_of_le (half_lt_self (lt_min zero_lt_one k)) (min_le_left _ _)
  have f : e * (|a|+|b|+1) < a - b :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le
      (half_lt_self (lt_min zero_lt_one k)) (min_le_right _ _))
  filter_upwards [accuracy t s d u j p,eventually_gt_atTop 1] with X r x
  have z := Moving.positive x
  rw [←abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) j),←abs_mul,mul_sub,
    ←mul_assoc,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) j)] at r
  have c := transfer z p v f r
  exact ⟨fun i => c.1 (mul_le_mul_of_nonneg_right i z.le),
    fun i => lt_of_mul_lt_mul_right (c.2 i) z.le⟩


end
end GapTwo.Mirror
