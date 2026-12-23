module
public import SwitchWitness

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


open TwinCharge
namespace Example


theorem counts :
    (∀ r ∈ (P+2).primeFactors, C.a ≤ (r:ℝ)) ∧
    TwinBins.count C.a C.b (P+2) = 5 ∧ TwinBins.count C.b C.c (P+2) = 0 ∧
    TwinBins.count C.c C.d (P+2) = 0 ∧ TwinBins.count C.d C.e (P+2) = 1 ∧
    TwinBins.count C.d V.d (P+2) = 1 := by
  obtain ⟨a,b,c,d⟩ := endpoints
  have e := C.bc
  have f := C.cd
  have g : V.d ≤ C.e := V.de.trans_eq (trial X).last
  have inside (r : ℕ) (p : 17≤r) (q : r≤31) :
      C.a ≤ r ∧ (r:ℝ)<C.b ∧ ¬C.b≤r ∧ ¬C.c≤r ∧ ¬C.d≤r := by
    have m : (17:ℝ)≤r := by exact_mod_cast p
    have n : (r:ℝ)≤31 := by exact_mod_cast q
    constructor
    · exact a.trans m
    have j := n.trans_lt b
    exact ⟨j,not_le.mpr j,not_le.mpr (j.trans_le e),not_le.mpr (j.trans_le (e.trans f))⟩
  have q17 := inside 17 (by decide) (by decide)
  have q19 := inside 19 (by decide) (by decide)
  have q23 := inside 23 (by decide) (by decide)
  have q29 := inside 29 (by decide) (by decide)
  have q31 := inside 31 (by decide) (by decide)
  have other : C.a ≤ (239:ℝ) ∧ ¬ (239:ℝ) < C.b ∧ ¬ (239:ℝ) < C.c ∧
      ¬ (239:ℝ) < C.d ∧ (239:ℝ) < C.e :=
    ⟨by linarith only [a],not_lt.mpr ((e.trans f).trans c),not_lt.mpr (f.trans c),
      not_lt.mpr c,d.trans_le g⟩
  simp only [Nat.cast_ofNat] at q17 q19 q23 q29 q31
  unfold TwinBins.count
  rw [factor_set]
  simp only [factors,filter_insert,filter_singleton, Nat.cast_ofNat, q17,q19,q23,q29,q31,other,c,d,
    false_and,and_false,true_and, ↓reduceIte,mem_insert,mem_singleton]
  norm_num
  exact ⟨q17.1,q19.1,q23.1,q29.1,q31.1,other.1⟩

theorem strict : P ∈ TwinBins.starts X ∧ oldFee (trial X) P = 5 ∧ newFee (trial X) P = 0 := by
  obtain ⟨rough,i,j,k,l,t⟩ := counts
  have a : TwinCharge.delta C V (P+2) = 1 := by
    rw [TwinCharge.delta,ite_eq_left rough,t]
  have b : weight C (P+2) = 2 := by
    rw [weight,ite_eq_left rough,i,j,k,l]
    decide
  have c : weight V (P+2) = 6 := by
    rw [adj C V (trial X).lower (trial X).mid (trial X).high (trial X).last
      (trial X).higher,b,i,a]
    decide
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by decide⟩,prime⟩,?_⟩
  change (TwinBins.count C.a C.b (P+2):ℝ) * TwinCharge.delta C V (P+2) +
      (TwinBins.repair (weight V (P+2)):ℝ) = 5 ∧
      max 0 ((TwinCharge.delta C V (P+2):ℝ) - weight C (P+2)) = 0
  norm_num [i,a,b,c,TwinBins.repair]


end Example

end
end Calculator.Switching
