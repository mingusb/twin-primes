module
public import BranchSources

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge

/-- A representation of the centred error by residue-class boxes.
A boundary or smoothing error is charged separately. -/
def boundary (a : Task) (x : ℕ) (t : ℕ → Tree) (l : FeePlan x) :=
  max 0 (a.bias x t - l.totalAt delta)

theorem bound_boxes (h : AP) {ε : ℝ} (p : 0 < ε) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ l : FeePlan x, l.valid ε →
      l.totalAt delta ≤ l.cost/(log x)^B := by
  filter_upwards [all_scales h p B] with x j
  intro l v
  unfold FeePlan.totalAt FeePlan.cost
  rw [sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mul_div_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (j _ (v i hi)) (abs_nonneg _)

def Price (a : Task) (c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ j : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ (t : ℕ → Tree) (l : FeePlan x),
      a.suitable x t ∧ l.valid ε ∧ l.cost ≤ x*(log x)^j ∧
      a.mean x t + boundary a x t l ≤ (c+δ)*forecast x

theorem pieces {z b v H c d r : ℝ} (hr : 0 < r)
    (A : z ≤ (1+r)*v+b) (C : b ≤ d+r*H) (n : 0 ≤ d)
    (W : v+d ≤ c*H) : z ≤ ((1+r)*c+r)*H := by
  linarith only [A,C,mul_nonneg hr.le n,mul_le_mul_of_nonneg_left W
    (show 0 ≤ 1+r by positivity)]

theorem from_tree (h : AP) {a : Task} {c : ℝ} (v : Price a c) :
    TwinCharge.up a.cost c := by
  intro ε p
  let d := ε/2
  have pd : 0 < d := by unfold d; positivity
  let r := d/(|c|+d+1)
  have pr : 0 < r := by unfold r; positivity
  have h1 : (1+r)*(c+d)+r ≤ c+ε := by
    have eq : r*(|c|+d+1)=d := div_mul_cancel₀ d (by positivity)
    unfold d at eq ⊢
    linarith only [eq,mul_le_mul_of_nonneg_left (le_abs_self c) pr.le]
  obtain ⟨s,hp,j,b⟩ := v _ pd
  filter_upwards [b,Task.bound pr,bound_boxes h hp (j+3),normalized pr j] with x k g u e
  obtain ⟨t,l,ok,valid,w,budget⟩ := k
  have q : a.bias x t ≤ boundary a x t l + r*forecast x := by
    have hi : a.bias x t - l.totalAt delta ≤ boundary a x t l := le_max_right ..
    linarith only [hi,(u l valid).trans (e _ w)]
  exact (pieces pr (g a t ok) q (le_max_left ..) budget).trans
    (mul_le_mul_of_nonneg_right h1 (forecast_ge x))


end
end Calculator.Branch
