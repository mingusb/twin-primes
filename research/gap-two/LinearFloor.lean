import LinearWeights

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

variable {k a b : ℝ}

def creditReal (k a : ℝ) :=
  exp (-eulerMascheroniConstant) * k * jr1965f (a*k)

theorem late (p : 0 < k) (u : 0 < a) (l : 2 < a*k) (s : a < 1/2)
    (c : b < creditReal k a) : ∀ᶠ X : ℕ in atTop, b < ratio X k := by
  obtain ⟨z,i,j⟩ := exists_between c
  obtain ⟨B,r⟩ := rosser p u l s (sub_pos.mpr i)
  filter_upwards [r,(payoff_limit p u B).eventually (lt_mem_nhds j),
    eventually_gt_atTop 1] with X y w x
  have h := Moving.positive x
  rw [div_mul_eq_mul_div,lt_div_iff₀ h] at w
  rw [ratio,lt_div_iff₀ h]
  linarith only [y,w]

/-- First take a fixed exponent below one half. Only the
limiting constant is evaluated at one half. -/
theorem threshold_real (p : 4 < k) (c : b < creditReal k (1/2)) :
    ∀ᶠ X : ℕ in atTop, b < ratio X k := by
  have g : 2 < (1/2:ℝ) * k := by linarith only [p]
  have w : Tendsto (fun a : ℝ => a*k) (𝓝[<] (1/2:ℝ)) (𝓝 ((1/2:ℝ)*k)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const (k:ℝ))
  have h : Tendsto (creditReal k) (𝓝[<] (1/2:ℝ)) (𝓝 (creditReal k (1/2))) :=
    (((continuousOn_jr1965f.continuousAt
      (Ioi_mem_nhds (by linarith only [g] : (0:ℝ) < 1/2*k))).tendsto.comp w).const_mul _)
  have x : ∀ᶠ a in 𝓝[<] (1/2:ℝ), 0 < a :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨a,⟨⟨s,l⟩,v⟩,t⟩ := (((x.and (w.eventually (lt_mem_nhds g))).and
    (h.eventually (lt_mem_nhds c))).and self_mem_nhdsWithin).exists
  exact late (by linarith) s l t v

theorem stated_real (p : 4 < k) (t : k ≤ 8) :
    creditReal k (1/2) = 4 * log ((k:ℝ)/2 - 1) := by
  have y : 0 < (k:ℝ) := by linarith
  rw [creditReal,one_div,mul_comm (2:ℝ)⁻¹,←div_eq_mul_inv,
    first_interval (by linarith) (by linarith),exp_neg]
  field_simp
  ring

def credit (k : ℕ) (a : ℝ) :=
  exp (-eulerMascheroniConstant) * k * jr1965f (a*k)

theorem threshold {k : ℕ} (p : 5 ≤ k) (c : b < credit k (1/2)) :
    ∀ᶠ X : ℕ in atTop, b < population X k :=
  threshold_real (k:=(k:ℝ)) (by exact_mod_cast (show 4 < k by omega)) c

theorem stated {k : ℕ} (p : 5 ≤ k) (t : k ≤ 8) :
    credit k (1/2) = 4 * log ((k:ℝ)/2 - 1) :=
  stated_real (k:=(k:ℝ)) (by exact_mod_cast (show 4 < k by omega)) (by exact_mod_cast t)

#print axioms late
#print axioms threshold_real
#print axioms stated_real
#print axioms threshold
#print axioms stated
end
end GapTwo.Linear
