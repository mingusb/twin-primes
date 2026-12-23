import ChenLimit

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

/-- Apply the same cancellations as those on the measured
moments to the exponential generating series. -/
def generator : ℕ → ℝ → ℝ
  | 0, t => t * exp t
  | m+1, t => (generator m t - 2^(m+1) * generator m (t/2)) / (2^(m+1)-1)

def term (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  Lift.residual m (k+1) * t^(k+1) / gain m / k.factorial

def full (m : ℕ) (t : ℝ) := generator m t - term m t m

theorem generation (m : ℕ) (t : ℝ) : HasSum (term m t) (generator m t) := by
  induction m generalizing t with
  | zero =>
    have h : HasSum (fun k : ℕ => t^k / k.factorial) (exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp t
    rw [generator]
    apply (h.mul_left t).congr_fun
    intro k
    simp only [term,Lift.residual,gain,pow_succ]
    ring
  | succ m ih =>
    rw [generator]
    apply (((ih t).sub ((ih (t/2)).mul_left (2^(m+1)))).div_const (2^(m+1)-1)).congr_fun
    intro k
    simp only [term,Lift.residual,gain,div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem leading_term (m : ℕ) (t : ℝ) :
    term m t m = t^(m+1) / (2^tri m * m.factorial) := by
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge m)
  have h : (0:ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [term,show Lift.residual m (m+1) = gain m / 2^tri m from (eq_div_iff (by positivity)).mpr (lead m)]
  field_simp

theorem summation (m : ℕ) (t : ℝ) : HasSum (fee m t) (full m t) := by
  have k := (hasSum_nat_add_iff' (m+1)).mpr (generation m t)
  have v : ∑ i ∈ range m, term m t i = 0 := by
    apply sum_eq_zero
    intro i u
    rw [term,zero_after (by omega) (mem_range.mp u),zero_mul,zero_div,zero_div]
  rw [sum_range_succ,v,zero_add] at k
  apply k.congr_fun
  intro i
  rw [fee,penalty,term,add_comm i (m+1),Nat.add_assoc (m+1) i 1]

theorem all_charges {b t : ℝ} {m : ℕ} (a : 0 ≤ t) (h : b < 0.34325 * full m t) :
    ∀ᶠ X : ℕ in atTop, b * resolution X < debt m (t/Drift.scale X) X / gain m :=
  closed_chain a (summation m t) h

#print axioms generation
#print axioms leading_term
#print axioms summation
#print axioms all_charges
end
end GapTwo.Chen
