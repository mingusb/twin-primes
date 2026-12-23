module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import LadderModel

@[expose] public section


namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Survivor.Barrier (g)
variable {F : Finset ℕ} {q : ℕ}

/-- Elementary symmetric sums require distinct primes. Repetitions
are allowed on the right, giving the factorial gain. -/
theorem moments (h : Tail.Good F) (r : ℕ) :
    (r.factorial:ℝ) * Drift.sym r F g ≤ (Drift.center F)^r := by
  induction F using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [Drift.sym]
    | succ r => simp [Drift.sym,Drift.center,powersetCard_eq_filter,Finset.filter_singleton]
  | @insert q F a ih =>
    have u := h.sub (subset_insert q F)
    have b := (Barrier.g_pos (h q (mem_insert_self _ _)).1).1
    have c : 0 ≤ Drift.center F := sum_nonneg (fun p m => (Barrier.g_pos (u p m).1).1)
    cases r with
    | zero => simp [Drift.sym]
    | succ r =>
      have e := pow_add_mul_le_add_pow c (show 0 ≤ 2*Drift.center F + g q by positivity) (r+1)
      rw [Nat.succ_sub_one] at e
      rw [Drift.sym_step a,show Drift.center (insert q F) = Drift.center F + g q
        from (sum_insert a (f:=g)).trans (add_comm _ _),mul_add]
      refine le_trans (add_le_add (ih u (r+1)) ?_) e
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ih u r) (Nat.cast_nonneg (r+1))) b)

def approx (F : Finset ℕ) (t : ℕ) :=
  ∑ S ∈ F.powerset with S.card ≤ t, (-1:ℝ)^S.card * ∏ p ∈ S, g p

theorem step (a : q ∉ F) (t : ℕ) :
    approx (insert q F) (t+1) = approx F (t+1) - g q * approx F t := by
  simp only [approx,sum_filter]
  rw [sum_powerset_insert a,sub_eq_add_neg,Finset.mul_sum,←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun S i => ?_
  have b : q ∉ S := fun x => a (mem_powerset.mp i x)
  rw [card_insert_of_notMem b,prod_insert b,pow_succ]
  by_cases l : S.card ≤ t
  · rw [if_pos l,if_pos (by omega)];ring
  · rw [if_neg l,if_neg (by omega),mul_zero,neg_zero]



end
end GapTwo.Ladder
