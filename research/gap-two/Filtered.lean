import RoughTriple
import Strip.JointCount

/-! Unconditional filtered comparison. The first term is evaluated on
starts with up to four factors. Only the last implication imposes an
additional estimate, explicitly on the contribution of composite starts. -/
namespace GapTwo.Left
open Strip Strip.Survivor.Ordinary Finset Real Filter Classical GapTwo.Shared
open ArithmeticFunction hiding log
noncomputable section

def allowed (X : ℕ) := (window X).filter (pass (cut X))
def balance (X : ℕ) := ∑ n ∈ allowed X, value X n

theorem balance_eq (X : ℕ) :
    balance X = ((plus X (cut X)).card:ℝ) - (minus X (cut X)).card := by
  unfold balance allowed
  simp only [value,sum_sub_distrib,sum_boole,plus,minus,positives,negatives,
    filter_filter,and_comm]

theorem lower_balance : ∀ᶠ X : ℕ in atTop, 0.00247 * forecast X < balance X := by
  filter_upwards [start_bound,triple_bound] with X p d
  rw [balance_eq]
  linarith only [p,d]

theorem four {X n : ℕ} (x : 1 < X) (h : n ∈ allowed X) : cardFactors n ≤ 4 := by
  obtain ⟨w,p⟩ := mem_filter.mp h
  obtain ⟨lo,hi⟩ := mem_Ioc.mp w
  have b := threshold (r:=22/25) (by norm_num) (by omega : 1 ≤ X) p
  have l : (1:ℝ) ≤ 2*X := by exact_mod_cast (show 1 ≤ 2*X by omega)
  have t := (Real.rpow_le_rpow_of_exponent_le l
    (by norm_num : (1:ℝ)/5 ≤ 22/25*(3/11))).trans_lt b
  have u := pow_lt_pow_left₀ t (by positivity) (by norm_num : (5:ℕ)≠0)
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/5*((5:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at u
  have v : 2*X < n.minFac^5 := by exact_mod_cast u
  exact Nat.le_of_lt_succ (Joint.countLimit (by omega : 2 ≤ n) (hi.trans_lt v))

theorem filtered_positive : ∀ᶠ X : ℕ in atTop,
    0.00247 * forecast X < ∑ n ∈ (window X).filter
      (fun n => pass (cut X) n ∧ cardFactors n ≤ 4), value X n := by
  filter_upwards [lower_balance,eventually_gt_atTop 1] with X b x
  have f : (window X).filter (fun n => pass (cut X) n ∧ cardFactors n ≤ 4) = allowed X := by
    rw [←filter_filter,←show allowed X = (window X).filter (pass (cut X)) by rfl]
    exact filter_eq_self.mpr (fun _ h => four x h)
  rwa [f]

#print axioms balance_eq
#print axioms lower_balance
#print axioms four
#print axioms filtered_positive
end
end GapTwo.Left
