module
public import MathlibNt.SieveTheory.Liu.Weights.LiuWeightHarmonic
public import MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969Ordinary418Specialization

@[expose] public section


/-! Pointwise envelopes for the literal Liu main term. The additive
normalization κ is unrestricted; no distribution hypothesis is introduced. -/

noncomputable section
open Finset
open scoped BigOperators
namespace MathlibNt.SieveTheory.LiuWeight


/-- The fixed coefficient costs only the lower endpoint log 2. -/
def liuPanLiEnvelopeConstant (κ : ℝ) : ℝ :=
  liuLogarithmicIntegralUpperConstant κ / Real.log 2

theorem liuPanLiEnvelopeConstant_pos (κ : ℝ) :
    0 < liuPanLiEnvelopeConstant κ := by
  unfold liuPanLiEnvelopeConstant liuLogarithmicIntegralUpperConstant
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

theorem liuPanLiEnvelopeConstant_nonneg (κ : ℝ) :
    0 ≤ liuPanLiEnvelopeConstant κ :=
  (liuPanLiEnvelopeConstant_pos κ).le










end MathlibNt.SieveTheory.LiuWeight