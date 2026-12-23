import SwitchStrict

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open ChenCharge
def Eligible (x n : ℕ) := n+2 ≤ x ∧ Squarefree (n+2) ∧ clean x n ∧ 3 ≤ (fac n).card

/-- The input n is not tested for primality in this function. -/
def fee21 (x n : ℕ) := if Eligible x n then max 0 (ChenCharge.weight x n) else 0
def new21 (x : ℕ) := ∑ n ∈ TwinBins.starts x, fee21 x n

theorem invalid {p x : ℕ} (m : 3 ≤ (fac p).card) : p ∉ chenSet x := by
  intro a
  obtain ⟨_,_,r,q,g,f,t⟩ := mem_filter.mp a
  unfold fac at m
  rw [←t] at m
  rcases g with rfl | g
  · rw [one_mul,f.primeFactors,card_singleton] at m
    omega
  · rw [Nat.primeFactors_mul g.ne_zero f.ne_zero,g.primeFactors,f.primeFactors] at m
    have b := card_union_le ({r}:Finset ℕ) {q}
    rw [card_singleton,card_singleton] at b
    omega

theorem at_most_two {n x : ℕ} (a : (fac n).card ≤ 2) : ChenCharge.weight x n ≤ 4 := by
  have v : k x n ≤ 2 := (card_filter_le (fac n) (fun r => size x r < 5/36)).trans a
  have e : 0 ≤ (l x n:ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (k x n) 1 with g | g | g
  · linarith only [no_small (show k x n = 0 by omega),e]
  · linarith only [one_small g,e]
  · rw [many g]
    have h := light x n
    rw [show k x n=2 by omega] at h
    push_cast at h
    linarith only [h]

theorem min_fee {n x : ℕ} (h : n ∈ supp x) (v : ℝ) :
    fee21 x n ≤ v ↔ 0 ≤ v ∧ ChenCharge.weight x n ≤ pay x n + v := by
  obtain ⟨_,a,b,c⟩ := spec h
  by_cases t : 3 ≤ (fac n).card
  · rw [fee21,ite_eq_left (show Eligible x n from ⟨a,b,c,t⟩),pay,ite_eq_right (invalid t),
      zero_add,max_le_iff]
  have s : (fac n).card ≤ 2 := by omega
  rw [fee21,ite_eq_right (show ¬Eligible x n from fun q => t q.2.2.2),
      pay,ite_eq_left (low_product h s)]
  exact ⟨fun p => ⟨p,(at_most_two s).trans (le_add_of_nonneg_right p)⟩,And.left⟩

theorem comparison (x : ℕ) :
    marked x ≤ 4*chenCount x + new21 x ∧
    new21 x ≤ charges x + Marked.singles x + ChenCharge.extra x := by
  have o : new21 x = ∑ n ∈ supp x, fee21 x n := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n m e
    exact ite_eq_right (show ¬Eligible x n from fun w =>
      e (mem_filter.mpr ⟨m,w.1,w.2.1,w.2.2.1⟩))
  rw [o]
  constructor
  · apply le_trans _ (add_le_add_left (two x) _)
    rw [←sum_add_distrib]
    exact sum_le_sum fun n h => ((min_fee h _).mp le_rfl).2
  · apply le_trans _ (add_le_add (add_le_add (fee_le x) (singles x)) le_rfl)
    unfold ChenCharge.extra
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun n h => (min_fee h _).mpr ⟨?_,?_⟩
    · exact add_nonneg (add_nonneg (fee_ge ..) (Nat.cast_nonneg _)) (le_max_left _ _)
    · linarith only [ChenCharge.pointwise h]

#print axioms min_fee
#print axioms comparison

end
end Calculator.Switching
