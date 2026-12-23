module
public import SieveArea

@[expose] public section


/-! left half of the integral in Ibarra (10.1). The list starts with
zero and follows (a-0.326)c_j = a c_{j-1} + [z^j]odds. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real MeasureTheory Set
noncomputable section

set_option maxHeartbeats 7000000
set_option maxRecDepth 16384

def leftPoly : List ℝ :=
  [0,
   1000/87,
   250000/7569,
   65023000/658503,
   16255750000/57289761,
   4075395452200/4984209207,
   1018848863050000/433626201009,
   1783419136538509000/264078356414481,
   445854784134627250000/22974817008059847,
   111463696033656812500000/1998809079701206689,
   27865924008414203125000000/173896389934004981943,
   6966481002103550781250000000/15128985924258433429041,
   1741620250525887695312500000000/1316221775410483708326567,
   435405062631471923828125000000000/114511294460712082624411329,
   108851265657867980957031250000000000/9962482618081951188323785623,
   27212816414466995239257812500000000000/866735987773129753384169349201,
   6803204103616748809814453125000000000000/75406030936262288544422733380487,
   1700801025904187202453613281250000000000000/6560324691454819103364777804102369,
   425200256476046800613403320312500000000000000/570748248156569261992735668956906103]

theorem leftGood : Good (0.5) leftPoly := by
  intro z hz
  apply sub_nonneg.mp
  have e : odds z - value leftPoly 0 z * (0.5-0.326-0.5*z) =
      (0.5)*(425200256476046800613403320312500000000000000/570748248156569261992735668956906103)*z^19 := by
    norm_num [value,leftPoly,odds]
    ring
  rw [e]
  positivity

theorem leftPrimitive :
    0.011800059 < prim leftPoly 0 (factor (0.5) (0.5) 0.24589) -
                prim leftPoly 0 (factor (0.5) (0.5) 0.25) := by
  norm_num [prim,leftPoly,factor]

theorem leftBound : IntervalIntegrable rate volume 0.24589 0.25 ∧
    0.011800059 < ∫ t in (0.24589:ℝ)..0.25, rate t := by
  have v : ∀ t ∈ Icc (0.24589:ℝ) 0.25,
      0 < t ∧ PairBand.R t = (0.5)-(0.5)*t ∧ 0.326 ≤ (0.5)-(0.5)*t := by
    rintro t ⟨m,n⟩
    unfold PairBand.R
    rw [min_eq_left (by linarith)]
    exact ⟨by linarith,by ring,by linarith⟩
  obtain ⟨i,r⟩ := integrated leftPoly leftGood (by norm_num : (0.24589:ℝ) ≤ 0.25) v
  exact ⟨i,leftPrimitive.trans_le r⟩

#print axioms leftBound

end
end PrimeWindows.Benchmark.SieveDigits
