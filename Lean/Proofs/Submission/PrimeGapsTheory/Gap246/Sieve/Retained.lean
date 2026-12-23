/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.Gap246.Sieve.S1
public import Submission.PrimeGapsTheory.Sieve.S2m.Bilinear

/-!
# Bilinear errors for the enlarged sieve

Bombieri--Vinogradov estimates for bilinear forms whose weights have enlarged permissible
support.

## Main results

* `lem_bv_modulus`: Bounds the two-weight error under split support conditions.
* `lem_retained`: Bounds the retained-square and mixed errors.
-/

@[expose] public section

open Real

open Finset
open scoped ArithmeticFunction BigOperators

namespace Gaps246

open ArithmeticFunction zeta

/-- Transfer enlarged support to any sieve parameters with the same truncation exponent. -/
theorem epsPermissible_permissibleSupport_of_exponent_eq
    {k N : ℕ} {δ θ ε Θ Δ : ℝ} {lam : (Fin k → ℕ) → ℝ}
    (hp : epsPermissible k N δ θ ε lam)
    (hexp : Θ / 2 - Δ = (θ / 2 - δ) * (1 + ε))
    {d : Fin k → ℕ} (hd : lam d ≠ 0) :
    d ∈ Finset.permissibleSupport k ⌊(N : ℝ) ^ (Θ / 2 - Δ)⌋₊
      (PrimeGaps.sieveModulus N) := by
  obtain ⟨hpos, hprod, hcop, hsq⟩ := epsPermissible_conditions hp hd
  rw [Finset.mem_permissibleSupport_iff']
  refine ⟨fun i ↦ Nat.one_le_iff_ne_zero.mp (hpos i), ?_, hcop, hsq⟩
  apply Nat.le_floor
  rw [hexp]
  calc ((∏ i, d i : ℕ) : ℝ)
      ≤ (PrimeGaps.sieveTruncation N δ θ) ^ (1 + ε) := by
        simpa [Nat.cast_prod] using hprod
    _ = (↑N : ℝ) ^ ((θ / 2 - δ) * (1 + ε)) := by
      simp only [PrimeGaps.sieveTruncation]
      rw [← Real.rpow_mul (Nat.cast_nonneg N)]

/-- For two enlarged permissible weights, bundle the pointwise sum `|λ| + |λ'|` at the
auxiliary truncation parameters. -/
noncomputable def combinedWeight {k N : ℕ} {δ θ ε : ℝ} (lam lam' : (Fin k → ℕ) → ℝ)
    (hp : epsPermissible k N δ θ ε lam) (hp' : epsPermissible k N δ θ ε lam') :
    MaynardS2Error.SieveWeights k (↑N : ℝ) (auxTheta δ θ ε) (auxDelta δ θ ε) where
  lam := Finsupp.onFinset (Finset.permissibleSupport k ⌊(N : ℝ) ^
      (auxTheta δ θ ε / 2 - auxDelta δ θ ε)⌋₊ (PrimeGaps.sieveModulus N))
    (fun d ↦ |lam d| + |lam' d|) (by
    intro d hd
    rcases eq_or_ne (lam d) 0 with h | h
    · rcases eq_or_ne (lam' d) 0 with h' | h'
      · exact absurd (by rw [h, h']; simp) hd
      · exact epsPermissible_permissibleSupport_of_exponent_eq hp'
          (by rw [aux_exponent]; ring) h'
    · exact epsPermissible_permissibleSupport_of_exponent_eq hp
        (by rw [aux_exponent]; ring) h)
  support := Finsupp.support_onFinset_subset


/-- The two-weight bilinear error is dominated by the gated error of `|λ| + |λ'|`. -/
theorem twoWeightError_le_totalError {k N : ℕ} {δ θ ε : ℝ} (m : Fin k) (lam lam' : (Fin k → ℕ) → ℝ)
    (hp : epsPermissible k N δ θ ε lam) (hp' : epsPermissible k N δ θ ε lam') :
    PrimeGaps.twoWeightError k (N : ℝ) (PrimeGaps.sieveModulus N) m lam lam' ≤
      MaynardS2Error.gatedErrorContribution (N : ℝ) (PrimeGaps.sieveModulus N)
        (combinedWeight lam lam' hp hp').lam
        (fun d e ↦ d m = 1 ∧ e m = 1 ∧ lam d ≠ 0 ∧ lam' e ≠ 0) := by
  set w := combinedWeight lam lam' hp hp' with hwdef
  have hwlam : ∀ d, w.lam d = |lam d| + |lam' d| := fun d ↦ rfl
  set D := (MaynardS2Error.totalErrorContribution_finite_support w).toFinset with hDdef
  have hmemD : ∀ d, w.lam d ≠ 0 → d ∈ D := by
    intro d hd
    rwa [hDdef, Set.Finite.mem_toFinset]
  have hlamD : ∀ d, lam d ≠ 0 → d ∈ D := by
    intro d hd
    refine hmemD d ?_
    rw [hwlam d]
    have : (0 : ℝ) < |lam d| + |lam' d| := by
      have := abs_pos.mpr hd; positivity
    linarith
  have hlamD' : ∀ d, lam' d ≠ 0 → d ∈ D := by
    intro d hd
    refine hmemD d ?_
    rw [hwlam d]
    have : (0 : ℝ) < |lam d| + |lam' d| := by
      have := abs_pos.mpr hd; positivity
    linarith
  have hEnn : ∀ d e : Fin k → ℕ, 0 ≤ MaynardS2Error.windowError (↑N : ℝ)
        (PrimeGaps.qMod (PrimeGaps.sieveModulus N) d e) :=
    fun d e ↦ MaynardS2Error.windowError_nonneg _ _
  set G : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e ↦ if d m = 1 ∧ e m = 1 ∧ lam d * lam' e ≠ 0 then
      |lam d| * |lam' e| *
        MaynardS2Error.windowError (↑N : ℝ) (PrimeGaps.qMod (PrimeGaps.sieveModulus N) d e)
    else 0 with hGdef
  set F : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e ↦
    if (d m = 1 ∧ e m = 1 ∧ lam d ≠ 0 ∧ lam' e ≠ 0) ∧ w.lam d * w.lam e ≠ 0 then
      |w.lam d| * |w.lam e| *
        MaynardS2Error.windowError (↑N : ℝ) (PrimeGaps.qMod (PrimeGaps.sieveModulus N) d e)
    else 0 with hFdef
  have hGe0 : ∀ d e, e ∉ D → G d e = 0 := by
    intro d e he
    have hz : lam' e = 0 := by by_contra h; exact he (hlamD' e h)
    simp only [hGdef]; rw [if_neg (by rw [hz]; simp)]
  have hGd0 : ∀ d e, d ∉ D → G d e = 0 := by
    intro d e hd
    have hz : lam d = 0 := by by_contra h; exact hd (hlamD d h)
    simp only [hGdef]; rw [if_neg (by rw [hz]; simp)]
  have hGinner : ∀ d, (∑' e, G d e) = ∑ e ∈ D, G d e := fun d ↦ tsum_eq_sum (fun e he ↦ hGe0 d e he)
  have hGouter : PrimeGaps.twoWeightError k (N : ℝ) (PrimeGaps.sieveModulus N) m lam lam' =
        ∑ d ∈ D, ∑ e ∈ D, G d e := by
    rw [PrimeGaps.twoWeightError]
    have : (∑' d, ∑' e, G d e) = ∑ d ∈ D, ∑ e ∈ D, G d e := by
      rw [tsum_eq_sum (s := D) (fun d hd ↦ by
        rw [hGinner d]; exact Finset.sum_eq_zero (fun e _ ↦ hGd0 d e hd))]
      exact Finset.sum_congr rfl (fun d _ ↦ hGinner d)
    exact this
  have hFe0 : ∀ d e, e ∉ D → F d e = 0 := by
    intro d e he
    have hz : w.lam e = 0 := by by_contra h; exact he (hmemD e h)
    simp only [hFdef]; rw [if_neg (by rw [hz]; simp)]
  have hFd0 : ∀ d e, d ∉ D → F d e = 0 := by
    intro d e hd
    have hz : w.lam d = 0 := by by_contra h; exact hd (hmemD d h)
    simp only [hFdef]; rw [if_neg (by rw [hz]; simp)]
  have hFinner : ∀ d, (∑' e, F d e) = ∑ e ∈ D, F d e := fun d ↦ tsum_eq_sum (fun e he ↦ hFe0 d e he)
  have hFouter : MaynardS2Error.gatedErrorContribution (N : ℝ) (PrimeGaps.sieveModulus N) w.lam
      (fun d e ↦ d m = 1 ∧ e m = 1 ∧ lam d ≠ 0 ∧ lam' e ≠ 0) = ∑ d ∈ D, ∑ e ∈ D, F d e := by
    rw [MaynardS2Error.gatedErrorContribution]
    have : (∑' d, ∑' e, F d e) = ∑ d ∈ D, ∑ e ∈ D, F d e := by
      rw [tsum_eq_sum (s := D) (fun d hd ↦ by
        rw [hFinner d]; exact Finset.sum_eq_zero (fun e _ ↦ hFd0 d e hd))]
      exact Finset.sum_congr rfl (fun d _ ↦ hFinner d)
    exact this
  have hGF : ∀ d e, G d e ≤ F d e := by
    intro d e
    simp only [hGdef, hFdef]
    by_cases hc : d m = 1 ∧ e m = 1 ∧ lam d * lam' e ≠ 0
    · rw [if_pos hc]
      have hd0 : lam d ≠ 0 := fun h ↦ hc.2.2 (by rw [h]; ring)
      have he0 : lam' e ≠ 0 := fun h ↦ hc.2.2 (by rw [h]; ring)
      have hwd : w.lam d ≠ 0 := by
        rw [hwlam d]; have := abs_pos.mpr hd0; positivity
      have hwe : w.lam e ≠ 0 := by
        rw [hwlam e]; have := abs_pos.mpr he0; positivity
      rw [if_pos ⟨⟨hc.1, hc.2.1, hd0, he0⟩, mul_ne_zero hwd hwe⟩]
      have hle_d : |lam d| ≤ |w.lam d| := by
        rw [hwlam d, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |lam d| + |lam' d|)]
        exact le_add_of_nonneg_right (abs_nonneg _)
      have hle_e : |lam' e| ≤ |w.lam e| := by
        rw [hwlam e, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |lam e| + |lam' e|)]
        exact le_add_of_nonneg_left (abs_nonneg _)
      have hE := hEnn d e
      have h1 : |lam d| * |lam' e| ≤ |w.lam d| * |w.lam e| :=
        mul_le_mul hle_d hle_e (abs_nonneg _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 hE
    · rw [if_neg hc]
      split_ifs with hc2
      · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hEnn d e)
      · exact le_refl _
  rw [hGouter, hFouter]
  exact Finset.sum_le_sum (fun d _ ↦ Finset.sum_le_sum (fun e _ ↦ hGF d e))



end Gaps246
