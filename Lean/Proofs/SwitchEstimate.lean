module
public import SwitchMean

@[expose] public section


/-! The upper estimate stays uniform when a different subset of the
primes is excluded on each row. -/
namespace GapTwo.Switch
open GapTwo.Thin
open Strip Strip.Survivor Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
noncomputable section

theorem estimate : ∃ z₀ : ℝ, ∀ z ≥ z₀, 2 ≤ z → ∀ P ⊆ Barrier.head z,
    upperRosserSetDensitySum (Thin.unit 0) (level z) P ≤
      C * density P 0 := by
  obtain ⟨c,d,w⟩ := dimension
  have lem := MathlibNt.SieveTheory.dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract sourceParameters_twelve_third_five
  obtain ⟨z₀,e⟩ := lem c 0.000001 (by linarith) (by norm_num)
  refine ⟨z₀,?_⟩
  intro z l h P sub
  let r := (0:ℝ)
  have a : 0 ≤ r := le_rfl
  have b : r < 1 := zero_lt_one
  have zp : 0 ≤ z := by linarith
  have u := (good zp).sub sub
  let S := model u a b
  have cut : ∀ p ∈ S.prodPrimes.primeFactors, (p:ℝ) ≤ z := by
    rw [show S = _ from rfl,Thin.active]
    exact fun p m => ((Barrier.head_iff zp).mp (sub m)).2.1
  have f : (2:ℝ) = log (z^2)/log z := by
    have t := Real.log_pos (show 1 < z by linarith)
    rw [log_pow]
    push_cast
    field_simp
  have t := e S z (z^2) 2 l h (by positivity) (w u a b) cut f (by norm_num) (by norm_num)
  rw [mainSum_upperRosserWeight_eq_setDensitySum,sieveProductPrimeFactors] at t
  unfold S at t
  rw [Thin.active] at t
  have g : ∀ q ∈ P, (model u a b).nu q = unit r q :=
    fun _ m => nu_eq r (u _ m).2
  have m : upperRosserSetDensitySum (model u a b).nu (level z) P =
      upperRosserSetDensitySum (Thin.unit 0) (level z) P := by
    apply sum_congr rfl
    intro s h
    rw [prod_congr (s₂:=s) rfl (fun q m => g q (mem_powerset.mp h m))]
  have n : (∏ q ∈ P, (1 - (model u a b).nu q)) = density P 0 :=
    prod_congr rfl fun q i => congrArg (fun x : ℝ => 1-x) (g q i)
  change upperRosserSetDensitySum (Thin.unit r) (level z) P ≤ C * density P 0
  rw [←m,←n]
  exact t

#print axioms estimate
end
end GapTwo.Switch
