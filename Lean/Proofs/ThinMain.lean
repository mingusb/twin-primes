module
public import ThinModel

@[expose] public section


/-! Feed only the density polynomial to the analytic upper Rosser
theorem. The actual prime sums are handled separately in ThinFinite. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
noncomputable section

def level (z : ℝ) := ⌊z^2⌋₊ + 1
def density (P : Finset ℕ) (r : ℝ) := ∏ q ∈ P, (1 - unit r q)
def C := jurkatRichertUpperLinearSieveFactor 2 + 0.000001

theorem good {z : ℝ} (h : 0 ≤ z) : Tail.Good (Barrier.head z) := by
  intro p m
  obtain ⟨a,_,b⟩ := (Barrier.head_iff h).mp m
  exact ⟨a,b⟩

theorem Cpos : 0 < C := by
  rw [C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3)]
  positivity

theorem estimate : ∃ z₀ : ℝ, ∀ z ≥ z₀, 2 ≤ z → ∀ r : ℝ, 0 ≤ r → r < 1 →
    upperRosserSetDensitySum (unit r) (level z) (Barrier.head z) ≤
      C * density (Barrier.head z) r := by
  obtain ⟨c,d,w⟩ := dimension
  have lem := MathlibNt.SieveTheory.dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract sourceParameters_twelve_third_five
  obtain ⟨z₀,e⟩ := lem c 0.000001 (by linarith) (by norm_num)
  refine ⟨z₀,?_⟩
  intro z l h r a b
  have zp : 0 ≤ z := by linarith
  have u := good zp
  let S := model u a b
  have cut : ∀ p ∈ S.prodPrimes.primeFactors, (p:ℝ) ≤ z := by
    rw [show S = _ from rfl,active]
    exact fun p m => ((Barrier.head_iff zp).mp m).2.1
  have f : (2:ℝ) = log (z^2)/log z := by
    have t := Real.log_pos (show 1 < z by linarith)
    rw [log_pow]
    push_cast
    field_simp
  have t := e S z (z^2) 2 l h (by positivity) (w u a b) cut f (by norm_num) (by norm_num)
  rw [mainSum_upperRosserWeight_eq_setDensitySum,sieveProductPrimeFactors] at t
  unfold S at t
  rw [active] at t
  have g : ∀ q ∈ Barrier.head z, (model u a b).nu q = unit r q :=
    fun _ m => nu_eq r (u _ m).2
  have m : upperRosserSetDensitySum (model u a b).nu (level z) (Barrier.head z) =
      upperRosserSetDensitySum (unit r) (level z) (Barrier.head z) := by
    apply sum_congr rfl
    intro s h
    rw [prod_congr (s₂:=s) rfl (fun q m => g q (mem_powerset.mp h m))]
  have n : (∏ q ∈ Barrier.head z, (1 - (model u a b).nu q)) = density (Barrier.head z) r :=
    prod_congr rfl fun q i => congrArg (fun x : ℝ => 1-x) (g q i)
  rw [←m,←n]
  exact t

#print axioms estimate
end
end GapTwo.Thin
