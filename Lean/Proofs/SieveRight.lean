module
public import SieveArea

@[expose] public section


/-! right half of the integral in Ibarra (10.1). The list starts with
zero and follows (a-0.326)c_j = a c_{j-1} + [z^j]odds. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real MeasureTheory Set
noncomputable section

set_option maxHeartbeats 7000000
set_option maxRecDepth 16384

def rightPoly : List ℝ :=
  [0,
   1000/337,
   500000/113569,
   863569000/114818259,
   431784500000/38693753283,
   223631000656600/13039794856371,
   111815500328300000/4394410866597027,
   395748662015647027000/10366415234302386693,
   197874331007823513500000/3493481933959904315541,
   98937165503911756750000000/1177303411744487754337317,
   49468582751955878375000000000/396751249757892373211675829,
   24734291375977939187500000000000/133705171168409729772334754373,
   12367145687988969593750000000000000/45058642683754078933276812223701]

theorem rightGood : Good (1) rightPoly := by
  intro z hz
  apply sub_nonneg.mp
  have e : odds z - value rightPoly 0 z * (1-0.326-1*z) =
      (1)*(12367145687988969593750000000000000/45058642683754078933276812223701)*z^13 := by
    norm_num [value,rightPoly,odds]
    ring
  rw [e]
  positivity

theorem rightPrimitive :
    0.0266325538 < prim rightPoly 0 (factor (1) (2.5) 0.25) -
                prim rightPoly 0 (factor (1) (2.5) 0.264) := by
  norm_num [prim,rightPoly,factor]

theorem rightBound : IntervalIntegrable rate volume 0.25 0.264 ∧
    0.0266325538 < ∫ t in (0.25:ℝ)..0.264, rate t := by
  have v : ∀ t ∈ Icc (0.25:ℝ) 0.264,
      0 < t ∧ PairBand.R t = (1)-(2.5)*t ∧ 0.326 ≤ (1)-(2.5)*t := by
    rintro t ⟨m,n⟩
    unfold PairBand.R
    rw [min_eq_right (by linarith)]
    exact ⟨by linarith,by ring,by linarith⟩
  obtain ⟨i,r⟩ := integrated rightPoly rightGood (by norm_num : (0.25:ℝ) ≤ 0.264) v
  exact ⟨i,rightPrimitive.trans_le r⟩

#print axioms rightBound

end
end PrimeWindows.Benchmark.SieveDigits
