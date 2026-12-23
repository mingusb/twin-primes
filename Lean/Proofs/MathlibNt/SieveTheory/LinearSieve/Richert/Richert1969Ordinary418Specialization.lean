module
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/
public import MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969CombinedModulusEStar

@[expose] public section


/-!
# Richert 1969: specialization of ordinary (4.18) to Chen's weighted remainder

Frozen source:

* `references/richert-1969/richert-1969.pdf`, PDF pages 17--20,
  equation (4.18) and the Cauchy--Schwarz argument after (4.22);
* `references/richert-1969/VISION_TRANSCRIPTION.md`, sections 7 and 9.

This module specializes the quantified ordinary prefix-maximal
Bombieri--Vinogradov estimate to Chen's combined moduli.  The cutoff,
pointwise envelope, Lemma 3 payment, and logarithmic-integral normalization
shift are all discharged here.  No weighted Bombieri theorem is assumed.
-/

noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.Richert1969

open SwitchingPrinciple
open _root_.AnalyticNumberTheory.LargeSieve
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem primeProduct_le_totient_ratio
    {x d : ℕ} (hd : 1 ≤ d) (hdx : d ≤ x) :
    MertensTheorem.primeProduct x ≤ (d.totient : ℝ) / d := by
  let S := d.primeFactors
  let T := (Finset.range (x + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ)
  have hST : S ⊆ T := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ≤ d := Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpprime⟩
  have hf0 : ∀ p ∈ T, 0 ≤ f p := by
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    dsimp [f]
    have hpcast : (1 : ℝ) ≤ p := by exact_mod_cast hpprime.one_le
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hinv : 1 / (p : ℝ) ≤ 1 := (div_le_one hpR).2 hpcast
    linarith
  have hf1 : ∀ p ∈ T, f p ≤ 1 := by
    intro p hp
    dsimp [f]
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hprodS0 : 0 ≤ ∏ p ∈ S, f p :=
    Finset.prod_nonneg fun p hp => hf0 p (hST hp)
  have hdiff : ∏ p ∈ T \ S, f p ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp => hf0 p (Finset.sdiff_subset hp))
      (fun p hp => hf1 p (Finset.sdiff_subset hp))
  have hprod : (∏ p ∈ T, f p) ≤ ∏ p ∈ S, f p := by
    rw [← Finset.prod_sdiff hST]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff hprodS0
  have hEulerQ := Nat.totient_eq_mul_prod_factors d
  have hEulerR : (d.totient : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hmap := congrArg (algebraMap ℚ ℝ) hEulerQ
    simpa using hmap
  calc
    MertensTheorem.primeProduct x = ∏ p ∈ T, f p := rfl
    _ ≤ ∏ p ∈ S, f p := hprod
    _ = (d.totient : ℝ) / d := by
      rw [hEulerR]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (by omega : d ≠ 0)]
      rfl

/-- Mertens' product theorem pays the reciprocal totient in the pointwise
`m E*(N,m)` estimate, uniformly for `1 ≤ m ≤ N`. -/
theorem exists_reciprocal_totient_le_richert_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 2 ≤ N → 1 ≤ m → m ≤ N →
      (1 : ℝ) / m.totient ≤ C * Real.log N / m := by
  obtain ⟨c₁, _c₂, hc₁, hM⟩ :=
    MertensTheorem.primeProduct_asymptotic_order
  refine ⟨c₁⁻¹, inv_pos.mpr hc₁, ?_⟩
  intro N m hN hm hmN
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hphi : 0 < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlow : c₁ / Real.log N ≤ (m.totient : ℝ) / m :=
    (hM N hN).1.trans (primeProduct_le_totient_ratio hm hmN)
  have hcross : c₁ * (m : ℝ) ≤ (m.totient : ℝ) * Real.log N :=
    (div_le_div_iff₀ hlog hmR).mp hlow
  rw [div_le_div_iff₀ hphi hmR]
  calc
    1 * (m : ℝ) = c₁⁻¹ * (c₁ * (m : ℝ)) := by
      field_simp [ne_of_gt hc₁]
    _ ≤ c₁⁻¹ * ((m.totient : ℝ) * Real.log N) :=
      mul_le_mul_of_nonneg_left hcross (le_of_lt (inv_pos.mpr hc₁))
    _ = (c₁⁻¹ * Real.log N) * (m.totient : ℝ) := by ring



/-- One fixed positive constant in the Mertens reciprocal-totient bound. -/
noncomputable def richertReciprocalTotientConstant : ℝ :=
  Classical.choose exists_reciprocal_totient_le_richert_log_div

theorem richertReciprocalTotientConstant_pos :
    0 < richertReciprocalTotientConstant :=
  (Classical.choose_spec exists_reciprocal_totient_le_richert_log_div).1

theorem reciprocal_totient_le_richertConstant_log_div
    {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (1 : ℝ) / m.totient ≤
      richertReciprocalTotientConstant * Real.log N / m :=
  (Classical.choose_spec exists_reciprocal_totient_le_richert_log_div).2
    N m hN hm hmN























end MathlibNt.SieveTheory.Richert1969
