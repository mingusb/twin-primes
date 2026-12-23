import LiftInterpolate

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
open scoped Topology
noncomputable section

def weightSize (s : Finset ℕ) (p q : ℕ → ℝ) := 1 + ∑ j ∈ s, (|p j|+|q j|)
def adjustment (s : Finset ℕ) (J : ℕ) (r : ℝ) (p : ℕ → ℝ) :=
  ∑ j ∈ s, p j * r^(J-j)
def reserve (s : Finset ℕ) (J : ℕ) (r : ℝ) (p q : ℕ → ℝ) :=
  (r^J - adjustment s J r p)/(1 - adjustment s J r q)

theorem weight_ge_one (s : Finset ℕ) (p q : ℕ → ℝ) : 1 ≤ weightSize s p q := by
  rw [weightSize];exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

theorem adjust_small {s : Finset ℕ} {J : ℕ} {r : ℝ} (w : ∀ j ∈ s, j < J)
    (a : 0 < r) (b : r ≤ 1) (p : ℕ → ℝ) :
    |adjustment s J r p| ≤ (∑ j ∈ s, |p j|)*r := by
  rw [adjustment,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j m
  rw [abs_mul,abs_pow,abs_of_pos a]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one a.le b (by have := w j m;omega)) (abs_nonneg _)

theorem reserve_limit {s : Finset ℕ} {J : ℕ} {r : ℝ} {p q : ℕ → ℝ}
    (k : 0 < J) (w : ∀ j ∈ s, j < J) (a : 0 < r) (b : r ≤ 1)
    (small : weightSize s p q * r ≤ 1/2) :
    0 < 1 - adjustment s J r q ∧ |reserve s J r p q| ≤ 1 := by
  rw [weightSize,sum_add_distrib] at small
  have h : r^J ≤ r := pow_le_of_le_one a.le b k.ne'
  have e := adjust_small w a b p
  have f := adjust_small w a b q
  have t : |r^J - adjustment s J r p| + |adjustment s J r q| ≤ 1/2 := by
    have l := abs_sub (r^J) (adjustment s J r p)
    rw [abs_of_pos (by positivity : 0 < r^J)] at l
    linarith only [e,f,l,h,small]
  have v : 1/2 ≤ 1 - adjustment s J r q :=
    by linarith only [t,abs_nonneg (r^J - adjustment s J r p),le_abs_self (adjustment s J r q)]
  have u : 0 < 1 - adjustment s J r q := by linarith only [v]
  rw [reserve,abs_div,abs_of_pos u,div_le_one u]
  exact ⟨u,by linarith only [t,v,abs_nonneg (adjustment s J r q)]⟩

theorem rate_zero : Tendsto ratioRate atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x:=(1:ℝ)/2)).div_atTop Drift.scale_limit
  change Tendsto (fun X => 1/(2*Drift.scale X)) atTop (𝓝 0)
  simpa only [div_div] using t

#print axioms reserve_limit
#print axioms rate_zero
end
end GapTwo.Lift
