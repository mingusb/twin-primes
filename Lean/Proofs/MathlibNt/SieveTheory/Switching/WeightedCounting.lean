module
public import MathlibNt.SieveTheory.LinearSieve.DimensionOneLowerFactor
public import MathlibNt.SieveTheory.Switching.CorrectedSievePanBridge

@[expose] public section


/-!
# Weighted counting bridges and prime-power penalties

Corrected good and bad candidates give an exact counting bridge. Explicit
Mertens bounds, Jurkat--Richert integral coefficients, and proper-prime-power
estimates reduce positivity to stated uniform analytic inputs.

All declarations retain the `MathlibNt.SieveTheory.SwitchingPrinciple` namespace.
-/

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 6000000

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal




/-- The explicit penalty attached to a corrected candidate.  It records both
prime-factor multiplicities in the medium interval and canonical
medium/large/large triple witnesses. -/
noncomputable def correctedChenPenalty (N p : ℕ) : ℝ :=
  primePowerSum (N - p) (correctedChenZ N) (correctedChenY N) +
    tripleFactorCount (N - p) (correctedChenZ N) (correctedChenY N)

/-- The replacement switching sum associated with the corrected candidates.
Unlike the historical `chenOmega`, its factor multiplicity is explicit.  No
analytic upper bound or counting bridge is claimed for it yet. -/
noncomputable def correctedChenOmega (N : ℕ) : ℝ :=
  (correctedChenCandidates N).sum (correctedChenPenalty N)
















/-! ## Positivity from the uniform main-term lower bound -/







/-- **Ω upper-bound target**: uniformly, `correctedChenOmega ≤ cΩ·𝔖_trunc·N/log²N`,
with `(10/3) > cΩ/2`, so the main-term coefficient strictly exceeds the Ω/2 coefficient. -/
def CorrectedChenOmegaUpperBound : Prop :=
  ∃ cΩ : ℝ, (10 / 3 : ℝ) > cΩ / 2 ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → Even N →
      correctedChenOmega N ≤
        cΩ * AnalyticNumberTheory.Sieve.singularSeriesTruncated N (correctedChenZ N - 1) *
          (N : ℝ) / (log (N : ℝ)) ^ 2


/-

## The finite core of the Ω upper bound

The penalty `correctedChenOmega` splits into prime-power and triple-factor parts. The prime-power part
reduces to the finite count "multiplicity ≤ number of prime powers", the first step needed
for any switching-sieve Ω upper bound, complementary to the Selberg main-term identities. -/





/-- Chen's exact integral `J` from equation (26):
`∫₃⁴ du/u ∫₂ᵘ⁻¹ log(t-1)/t dt`. -/
noncomputable def jurkatRichertJ : ℝ :=
  ∫ u in (3 : ℝ)..4, jurkatRichertInnerIntegral u / u

/-- The inner Buchstab integral is nonnegative on the range used by Chen. -/
theorem jurkatRichertInnerIntegral_nonneg {u : ℝ} (hu3 : 3 ≤ u) :
    0 ≤ jurkatRichertInnerIntegral u := by
  unfold jurkatRichertInnerIntegral
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  have htPos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hlog : 0 ≤ Real.log (t - 1) :=
    Real.log_nonneg (by linarith [ht.1])
  exact div_nonneg hlog htPos.le

/-- Chen's base Buchstab integral is nonnegative. -/
theorem jurkatRichertJ_nonneg : 0 ≤ jurkatRichertJ := by
  unfold jurkatRichertJ
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  rcases hu with ⟨hu3, _⟩
  exact div_nonneg (jurkatRichertInnerIntegral_nonneg hu3) (by linarith)

/-- Chen's exact integral `K` from equations (26)--(27), after the paper's
change of variables `u = 5 - 10α`:
`∫₃⁴ 10/[u(5-u)] du ∫₂ᵘ⁻¹ log(t-1)/t dt`. -/
noncomputable def jurkatRichertK : ℝ :=
  ∫ u in (3 : ℝ)..4,
    10 / (u * (5 - u)) * jurkatRichertInnerIntegral u




namespace Internal

/-- The exact inner Buchstab integral is continuous on the range needed for
Chen's outer integral. -/
lemma continuousOn_jurkatRichertInnerIntegral :
    ContinuousOn jurkatRichertInnerIntegral (Set.Icc (3 : ℝ) 4) := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have hf : IntervalIntegrable f volume 2 3 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      intro t ht
      change t - 1 ≠ 0
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      linarith [ht.1]
    · exact continuousOn_id
    · intro t ht
      change t ≠ 0
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      linarith [ht.1]
  have hp : ContinuousOn (fun b => ∫ t in (2 : ℝ)..b, f t) (Set.Icc 2 3) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := (2 : ℝ)) hf
      (by
        rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
        constructor <;> norm_num)
    simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] using h
  unfold jurkatRichertInnerIntegral
  change ContinuousOn (fun u => (∫ t in (2 : ℝ)..u - 1, f t)) (Set.Icc 3 4)
  apply hp.comp (continuousOn_id.sub continuousOn_const)
  intro u hu
  change 2 ≤ u - 1 ∧ u - 1 ≤ 3
  constructor <;> linarith [hu.1, hu.2]

end Internal
















/-! ## Uniform prime-power bound -/








/-! ## The q¹ distribution input -/


end MathlibNt.SieveTheory.SwitchingPrinciple
