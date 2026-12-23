module
public import SwitchChen

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 110000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


open ChenCharge
namespace Example

theorem total20_aux (x n : ℕ) (p : n ∈ TwinBins.starts x)
    (h : newFee (TwinCharge.trial x) n < oldFee (TwinCharge.trial x) n) :
    new20 x < (TwinCharge.trial x).pairs x + payment (TwinCharge.trial x).next x := by
  unfold new20
  have v := sum_lt_sum (s:=TwinBins.starts x) (f:=newFee (TwinCharge.trial x))
      (g:=oldFee (TwinCharge.trial x)) (fun m _ => smaller (TwinCharge.trial x) m) ⟨n,p,h⟩
  simpa only [oldFee,restoredAt,sum_add_distrib,payment,TwinCharge.Change.pairs] using v

theorem strict21 :
    5003 ∈ supp 5005 ∧ j 5005 5003 = 1 ∧ fee21 5005 5003 = 0 ∧
    ChenCharge.weight 5005 5003 ≤ -2 ∧ (fac 5003).card = 4 := by
  have roots : fac 5003 = {5,7,11,13} := by
    have prod : ∏ d ∈ ({5,7,11,13} : Finset ℕ), d = 5003+2 := by norm_num
    unfold fac
    rw [←prod]
    exact Nat.primeFactors_prod (by norm_num)
  have roots' : (5003+2).primeFactors = {5,7,11,13} := roots
  have h : 5003 ∈ supp 5005 := by
    have sq := Nat.squarefree_prod_primeFactors (5003+2)
    have pr : ∏ d ∈ (5003+2).primeFactors, d = 5003+2 := by rw [roots']; norm_num
    rw [pr] at sq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by decide⟩,?_⟩,by decide,sq,?_⟩
    · norm_num
    · rw [clean,roots]; norm_num
  have v : k 5005 5003 = 0 := by rw [k,exact_small (by decide),roots];decide +kernel
  have t : l 5005 5003 = 3 := by rw [l,exact_mid (by decide),roots];decide +kernel
  have c := no_small v
  rw [t] at c
  push_cast at c
  have i : j 5005 5003 = 1 := by rw [j,singles_at h,roots'];decide +kernel
  refine ⟨h,i,?_,by linarith only [c],by rw [roots];decide +kernel⟩
  unfold fee21
  rw [max_eq_left (show ChenCharge.weight 5005 5003 ≤ 0 by linarith only [c])]
  simp

theorem total21_aux (x n : ℕ) (p : n ∈ supp x) (q : j x n = 1) (u : fee21 x n = 0) :
    new21 x < charges x + Marked.singles x + ChenCharge.extra x := by
  have o : new21 x = ∑ n ∈ supp x, fee21 x n := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n m e
    exact ite_eq_right (show ¬Eligible x n from fun w =>
      e (mem_filter.mpr ⟨m,w.1,w.2.1,w.2.2.1⟩))
  rw [o]
  apply lt_of_lt_of_le _ (add_le_add (add_le_add (fee_le x) (singles x)) le_rfl)
  unfold ChenCharge.extra
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_lt_sum
  · refine fun n h => (min_fee h _).mpr ⟨?_,?_⟩
    · exact add_nonneg (add_nonneg (fee_ge ..) (Nat.cast_nonneg _)) (le_max_left _ _)
    · linarith only [ChenCharge.pointwise h]
  · refine ⟨n,p,?_⟩
    rw [u,q,Nat.cast_one]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (fee_ge ..) one_pos)
      (le_max_left _ _)

#print axioms total20_aux

#print axioms total21_aux
end Example

end
end Calculator.Switching
