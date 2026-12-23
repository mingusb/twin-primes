import MultiLayout

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

def wt (t : ℝ) (j : ℕ) := t^j - (t/2)^j
def observed (X : ℕ) (tag : ℕ → ℕ) (a : ℝ) :=
  sample X tag (a/Drift.scale X) - sample X tag (a/Drift.scale X/2)

theorem by_labels (X : ℕ) (tag : ℕ → ℕ) (a : ℝ) :
    observed X tag a = ∑ p ∈ primes X, wt (a/Drift.scale X) (tag p) := by
  rw [observed,sample,sample,←sum_sub_distrib]
  rfl

theorem bounds {t : ℝ} (p : 0 ≤ t) (j : ℕ) :
    0 ≤ wt t j ∧ wt t j ≤ charge 0 t j := by
  simp only [charge,Lift.residual,gain,one_mul,div_one,wt]
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _),
    sub_le_self _ (by positivity)⟩

theorem small {t : ℝ} (p : 0 ≤ t) (h : t ≤ 1) (j : ℕ) : wt t (j+1) ≤ t := by
  exact (bounds p _).2.trans ((charge_bounds p _ (Nat.succ_pos j)).2.trans
    (pow_le_of_le_one p h (Nat.succ_ne_zero j)))

theorem components (t : ℝ) (j : ℕ) :
    wt t j = (charge 0 t j+charge 1 t j)/2 := by
  norm_num [wt,charge,Lift.residual,gain,div_pow]
  ring

theorem entry {X : ℕ} (p : 0 < Drift.scale X) (a : ℝ) (i : ℕ) :
    Profile.target X (i+1)*wt (a/Drift.scale X) (i+2) =
    0.34325 * ((fee 0 a i + Chen.term 1 a (1+i))/2) * resolution X := by
  have j := Nat.factorial_pos (1+i)
  rw [components,fee,Chen.penalty,Profile.target,charge,charge,Chen.term,resolution,
    Nat.zero_add,Nat.add_comm 1 i,div_pow,pow_succ (Drift.scale X)]
  norm_num [gain]
  field_simp
  ring

theorem main_cost {X n : ℕ} (p : 0 < Drift.scale X) (a : ℝ) :
    (∑ i ∈ range n, Profile.target X (i+1)*wt (a/Drift.scale X) (i+2)) =
    0.34325 * ((account 0 a n + subtotal 1 a n)/2) * resolution X := by
  simp_rw [entry p]
  rw [←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_div,sum_add_distrib]
  rfl

theorem rebate_three {X : ℕ} (p : 0 < Drift.scale X) (a : ℝ) :
    Profile.target X 1 * wt (a/Drift.scale X) 3 =
    0.34325 * (7/8) * a^3 * (resolution X / Drift.scale X) := by
  norm_num [Profile.target,wt,resolution]
  field_simp
  ring

#print axioms by_labels
#print axioms bounds
#print axioms small
#print axioms components
#print axioms entry
#print axioms main_cost
#print axioms rebate_three
end
end GapTwo.Multi
