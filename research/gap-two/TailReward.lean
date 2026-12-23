import TailLimit

/-! Transport pointwise limits at infinity to averages along p+2.
For each fixed cutoff K the empirical ±1 score per prime converges to −1.
This is compatible with arbitrarily many twin primes. -/
namespace GapTwo.Tail
open Strip Finset Filter Real
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def total (f : ℕ → ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, f (cardFactors (p+2))
def avg (f : ℕ → ℝ) (X : ℕ) := total f X / (primes X).card
def rule (K n : ℕ) : ℝ := if n = 1 then 1 else if K ≤ n then -1 else 0

theorem nonempty : ∀ᶠ X : ℕ in atTop, 0 < ((primes X).card:ℝ) := by
  filter_upwards [rare 1 zero_lt_one] with X h
  rw [one_mul] at h
  exact lt_of_le_of_lt (Nat.cast_nonneg _) h

theorem transfer {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (avg f) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨k,b⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp h) (ε/2) (half_pos e))
  let B := 1 + ∑ i ∈ range (k+1), |f i - L|
  have bpos : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg (fun _ _ => abs_nonneg _))
  filter_upwards [nonempty,rare k (show 0 < ε/2/B by positivity)] with X a s
  have u : |total f X - L * (primes X).card| ≤
      ((primes X).card:ℝ) * (ε/2) + ((few X k).card:ℝ) * B := by
    rw [total,mul_comm L,←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [few,←nsmul_eq_mul,←sum_const,←nsmul_eq_mul,←sum_const,
        sum_filter,←sum_add_distrib]
    refine sum_le_sum ?_
    intro p _
    split
    next l =>
      have t := single_le_sum (f:=fun i => |f i - L|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le l))
      unfold B
      linarith only [t,e]
    next l =>
      rw [add_zero]
      have t := b (cardFactors (p+2)) (le_of_not_ge l)
      exact (Real.dist_eq _ _ ▸ t.le : |f (cardFactors (p+2)) - L| ≤ ε/2)
  rw [Real.dist_eq,avg,div_sub' a.ne', mul_comm _ L,abs_div,abs_of_pos a,div_lt_iff₀ a]
  rw [div_mul_eq_mul_div,lt_div_iff₀ bpos] at s
  linarith only [u,s]

theorem rule_limit (K : ℕ) : Tendsto (avg (rule K)) atTop (𝓝 (-1)) := by
  apply transfer
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop K] with n h l
  simp [rule,ne_of_gt h,l]

theorem eventually_loses (K : ℕ) : ∀ᶠ X : ℕ in atTop, total (rule K) X < 0 := by
  filter_upwards [nonempty,(rule_limit K).eventually
    (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with X a t
  rwa [avg,div_lt_iff₀ a,zero_mul] at t

#print axioms transfer
#print axioms rule_limit
#print axioms eventually_loses
end
end GapTwo.Tail
