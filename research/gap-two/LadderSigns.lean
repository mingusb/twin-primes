import LadderSym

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
variable {F : Finset ℕ} {n : ℕ}

theorem model (h : Tail.Good F) (t : ℕ) :
    center (short F t) parity = approx F t := by
  rw [short,combos,center,sum_image (fun _ i _ j e => Tail.distinct h
    (mem_filter.mp i).1 (mem_filter.mp j).1 e)]
  refine sum_congr rfl fun S i => ?_
  have m := h.sub (mem_powerset.mp (mem_filter.mp i).1)
  rw [parity,Tail.factors m,coeff m]

theorem model_side (h : Tail.Good F) (t : ℕ) :
    0 ≤ (-1:ℝ)^t * (approx F t - V F) := by
  induction F using Finset.induction_on generalizing t with
  | empty => simp [approx,V,Finset.filter_singleton]
  | @insert q F a ih =>
    cases t with
    | zero =>
      have u : approx (insert q F) 0 = 1 := by
        have e : ((insert q F).powerset.filter (fun S => S.card ≤ 0)) = {∅} := by
          ext S
          simp
          rintro rfl; exact empty_subset _
        rw [approx,e];simp
      rw [u,pow_zero,one_mul]
      exact sub_nonneg.mpr (v01 h).2
    | succ t =>
      have v := h.sub (subset_insert q F)
      have z := (Barrier.g_pos (h q (mem_insert_self _ _)).1).1
      have p := add_nonneg (ih v (t+1)) (mul_nonneg z (ih v t))
      rw [step a,show V (insert q F) = (1-g q)*V F from prod_insert a]
      rw [pow_succ] at p ⊢
      exact p.trans_eq (by ring)

theorem actual_side (h : Tail.Good F) (n₀ : 0 < n) (t : ℕ) :
    0 ≤ (-1:ℝ)^t * (mask (short F t) parity n - (if n.Coprime (modulus F) then 1 else 0)) := by
  rw [short_value h n₀]
  simp only [allowed h]
  generalize Tail.hit F n = A
  induction A using Finset.induction_on with
  | empty => simp [Finset.filter_singleton]
  | @insert q A a _ =>
    rw [if_neg (insert_nonempty q A).ne_empty,sub_zero,cancellation a,
      mul_left_comm,←sq]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem advance (F : Finset ℕ) (t : ℕ) :
    approx F (t+1) = approx F t + (-1:ℝ)^(t+1) * Drift.sym (t+1) F g := by
  simp only [approx,Drift.sym,powersetCard_eq_filter,sum_filter,Finset.mul_sum]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases lt_trichotomy S.card (t+1) with e|e|e
  · rw [if_pos e.le,if_pos (by omega),if_neg e.ne,mul_zero,add_zero]
  · rw [if_pos e.le,if_neg (by omega),if_pos e,zero_add,e]
  · rw [if_neg (by omega),if_neg (by omega),if_neg e.ne',mul_zero,add_zero]

#print axioms model
#print axioms model_side
#print axioms actual_side
#print axioms advance
end
end GapTwo.Ladder
