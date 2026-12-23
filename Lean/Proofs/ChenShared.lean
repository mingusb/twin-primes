module
public import PairGamma
public import ChenThreshold

@[expose] public section

/-! Use exactly the same product-box coefficient as in the twin upper
estimate when crediting the removed six-prime region. This is a
specialization of the remaining-charge input, not a proof of that input.
The triple coefficient K still needs its separate distribution estimate. -/
namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues
open Calculator.TwinCharge
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

theorem li_saving : 3.26565567 * region liveC ≤ scaled li := by
  have p := Ceiling.price.1
  have h : 0 ≤ li := le_trans (by norm_num) p.le
  exact (mul_le_mul_of_nonneg_right p.le (by norm_num [region,liveC])).trans (rescale h)

theorem li_score : 1.288401377014254 ≤ livePool K (scaled li) denseJ := by
  have h : 1.288401377014254 ≤ livePool K (3.26565567*region liveC) denseJ := by
    norm_num [livePool,K,region,liveC,denseJ]
  unfold livePool at *
  linarith only [h,li_saving]

theorem li_pool (s : Rows) (h : Ordinary) (r : After extra (scaled li))
    (q : Cost K denseJ) : LargePool 1.288401377014254 :=
  parametric (before (signed_estimate s)) r h q (by norm_num [K]) li_score

theorem li_strips (s : LargePool 1.288401377014254)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    SmallPool 0.353237058272697 ∧ Supply 3372 5000 0.00785223522992 := by
  constructor
  · exact certified_floor s a (by norm_num [debitHi])
  · apply excluded_transfer s b
    push_cast
    have q := (PatternMass.ledger 15 (x:=5000/3372) (by decide +kernel)).2.2
    have d : PatternMass.hi 15 (5000/3372) ≤ 393931872294492/10^15 := by decide +kernel
    have u := q.trans ((Rat.cast_le (K:=ℝ)).mpr d)
    push_cast at u
    unfold K
    linarith only [u]

theorem shared (s : Rows) (h : Ordinary) (r : After extra (scaled li))
    (q : Cost K denseJ) (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    LargePool 1.288401377014254 ∧ SmallPool 0.353237058272697 ∧
      Supply 3372 5000 0.00785223522992 :=
  ⟨li_pool s h r q,li_strips (li_pool s h r q) a b⟩

#print axioms li_pool
#print axioms shared
end
end Calculator.ChenCharge
