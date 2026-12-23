/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.ArithmeticFunction.LYTransform.Specialized
public import Submission.PrimeGapsTheory.Foundations.SieveDatum
public import Submission.PrimeGapsTheory.Sieve.Transforms.YmSubstitute
public import Submission.PrimeGapsTheory.Variational.SmoothApprox

import Submission.PrimeGapsTheory.ForMathlib.NumberTheory.ArithmeticFunction.Moebius
import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Evaluation of transformed sieve weights

Evaluates the transform of the smooth Maynard sieve weights.

## Main results

* `lem_y_from_lambda_0`: Identifies the transform of the smooth sieve weights.
* `y_from_lambda`: Evaluates the transform under the simplex-support hypotheses.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius ENNReal

namespace PrimeGaps

/-- Each coordinate of a tuple with squarefree product is itself squarefree. -/
theorem coord_squarefree {k : ℕ} (e : Fin k → ℕ) (hsq : Squarefree (∏ i, e i))
    (i : Fin k) : Squarefree (e i) :=
  hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ i))


open scoped PrimeGaps

end PrimeGaps

open scoped PrimeGaps

/-- A continuous `F` supported in `𝓡 k` vanishes at the origin, since `0` lies in the closure of
`(𝓡 k)ᶜ` once `1 ≤ k`. -/
lemma F_zero_of_support_simplex {k : ℕ} (hk : 1 ≤ k) {F : EuclideanSpace ℝ (Fin k) → ℝ}
    (hF_cont : Continuous F) (hF_supp : Function.support F ⊆ 𝓡 k) :
    F 0 = 0 := by
  have hzero_in : (0 : EuclideanSpace ℝ (Fin k)) ∈ closure ((𝓡 k)ᶜ) := by
    obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    set g : ℝ → EuclideanSpace ℝ (Fin k) :=
      fun t ↦ WithLp.toLp 2 (Function.update (fun _ ↦ (0 : ℝ)) i0 t) with hg
    have hgcont : Continuous g := by
      refine (PiLp.continuous_toLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin k ↦ ℝ)).comp ?_
      refine continuous_pi (fun i ↦ ?_)
      by_cases hi : i = i0
      · subst hi
        simp only [Function.update_self]
        exact continuous_id
      · simp only [Function.update_of_ne hi]
        exact continuous_const
    have himg : g '' (Set.Iio 0) ⊆ (𝓡 k)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_compl_iff]
      intro hmem
      obtain ⟨hall, _⟩ := EuclideanSpace.mem_scaledStdSimplex_iff.mp hmem
      have hnn : (0 : ℝ) ≤ (g t) i0 := hall i0
      simp only [hg, PiLp.toLp_apply, Function.update_self] at hnn
      exact (not_le.mpr ht) hnn
    have h0mem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
      rw [closure_Iio]; exact Set.self_mem_Iic
    have : g 0 ∈ closure (g '' Set.Iio 0) :=
      image_closure_subset_closure_image hgcont ⟨0, h0mem, rfl⟩
    have hg0 : g 0 = (0 : EuclideanSpace ℝ (Fin k)) := by
      ext i
      by_cases hi : i = i0 <;> simp [hg, hi]
    rw [hg0] at this
    exact closure_mono himg this
  have hEq : Set.EqOn F (fun _ ↦ (0 : ℝ)) ((𝓡 k)ᶜ) := by
    intro x hx
    simp only [Set.mem_compl_iff] at hx
    by_contra hFx
    exact hx (hF_supp (by simpa [Function.mem_support] using hFx))
  simpa using (Set.EqOn.closure hEq hF_cont continuous_const) hzero_in

namespace PrimeGaps

/-- Simplex support forces the truncation `∏ᵢ rᵢ ≤ R`: if `F` is continuous, supported in `𝓡 k`,
and nonzero at `(log rᵢ / log R)ᵢ`, then the product of the coordinates is at most `R`. -/
lemma prod_le_R_of_F_ne_zero {k : ℕ} {R : ℝ} (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk : 1 ≤ k) (hR : 0 < R)
    (hF_cont : Continuous F) (hF_supp : Function.support F ⊆ 𝓡 k)
    (r : Fin k → ℕ) (hsq : Squarefree (∏ i, r i))
    (hFr : F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log R)) ≠ 0) :
    (↑(∏ i, r i) : ℝ) ≤ R := by
  have hr1 : ∀ i, 1 ≤ r i := fun i ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hsq.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hx_mem : (WithLp.toLp 2
      (fun i ↦ Real.log (r i) / Real.log R) : EuclideanSpace ℝ (Fin k)) ∈ 𝓡 k :=
    hF_supp (Function.mem_support.mpr hFr)
  obtain ⟨hnn, hsum⟩ := EuclideanSpace.mem_scaledStdSimplex_iff.mp hx_mem
  have hnn' : ∀ i, 0 ≤ Real.log (r i) / Real.log R :=
    fun i ↦ by simpa [PiLp.toLp_apply] using hnn i
  have hsum' : ∑ i, Real.log (r i) / Real.log R ≤ 1 := by
    simpa [PiLp.toLp_apply] using hsum
  by_cases hlogR : 0 < Real.log R
  · have hlogsum : ∑ i, Real.log (r i) ≤ Real.log R := by
      rwa [← Finset.sum_div, div_le_one hlogR] at hsum'
    have hne : ∀ i ∈ Finset.univ, (r i : ℝ) ≠ 0 := fun i _ ↦ by have := hr1 i; positivity
    have hprodlog : Real.log (∏ i, (r i : ℝ)) ≤ Real.log R := by
      rwa [Real.log_prod hne]
    have h1 : (0 : ℝ) < ∏ i, (r i : ℝ) := Finset.prod_pos fun i _ ↦ by have := hr1 i; positivity
    rw [Nat.cast_prod]
    have := Real.exp_le_exp.mpr hprodlog
    rwa [Real.exp_log h1, Real.exp_log hR] at this
  · exfalso
    apply hFr
    have hx0 : (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log R) :
          EuclideanSpace ℝ (Fin k)) = 0 := by
      ext i
      simp only [PiLp.zero_apply]
      change (WithLp.toLp 2 (fun j ↦ Real.log (r j) / Real.log R) : EuclideanSpace ℝ (Fin k)) i = 0
      rw [PiLp.toLp_apply]
      have h1 : 0 ≤ Real.log (r i) := Real.log_nonneg (by exact_mod_cast hr1 i)
      have hle0 : Real.log (r i) / Real.log R ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos h1 (not_lt.mp hlogR)
      exact le_antisymm hle0 (hnn' i)
    rw [hx0]
    exact F_zero_of_support_simplex hk hF_cont hF_supp

open Finset in
/-- Pointwise evaluation of the Maynard--Tao change of variables. For `F` continuous and supported
in the simplex `𝓡 k`, the transform `lToY` of the sieve weight `l₀ R W (F ∘ WithLp.toLp 2)` takes
the value `F (log r₁ / log R, …, log r_k / log R)` at every tuple `r` whose product is squarefree
and coprime to `W`, and `0` at every other tuple. -/
theorem lToY_l₀_apply {k W : ℕ} {R : ℝ} (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk : 1 ≤ k) (hR : 0 < R) (hF_cont : Continuous F)
    (hF_supp : Function.support F ⊆ 𝓡 k) (r : Fin k → ℕ) :
    lToY (l₀ R W (fun x ↦ F (WithLp.toLp 2 x))) r =
      if Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W then
        F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log R))
      else 0 := by
  classical
  have hYsupp : ∀ s : Fin k → ℕ, (if Squarefree (∏ i, s i) ∧ (∏ i, s i).Coprime W then
        F (WithLp.toLp 2 (fun i ↦ Real.log (s i) / Real.log R))
        else 0) ≠ 0 →
      s ∈ permissibleSupport k ⌊R⌋₊ W := by
    intro s hs
    by_cases hc : Squarefree (∏ i, s i) ∧ (∏ i, s i).Coprime W
    · rw [if_pos hc] at hs
      rw [mem_permissibleSupport_iff]
      exact ⟨Nat.le_floor (prod_le_R_of_F_ne_zero F hk hR hF_cont hF_supp s hc.1 hs), hc.2, hc.1⟩
    · rw [if_neg hc] at hs; exact absurd rfl hs
  obtain ⟨Y, hY_perm, hYval⟩ : ∃ Y : (Fin k → ℕ) →₀ ℝ, Y.HasPermissibleSupport ⌊R⌋₊ W ∧
        ∀ s, Y s = if Squarefree (∏ i, s i) ∧ (∏ i, s i).Coprime W then
          F (WithLp.toLp 2 (fun i ↦ Real.log (s i) / Real.log R))
          else 0 :=
    ⟨Finsupp.onFinset (permissibleSupport k ⌊R⌋₊ W) _ hYsupp,
      Finsupp.support_onFinset_subset, fun _ ↦ Finsupp.onFinset_apply⟩
  have key : yToL Y = l₀ R W (fun x ↦ F (WithLp.toLp 2 x)) := by
    refine Finsupp.ext fun d ↦ ?_
    rw [yToL_apply hY_perm, l₀_apply]
    congr 1
    rw [Finsupp.sum_of_support_subset Y hY_perm _ (fun s _ ↦ by simp), Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := mem_permissibleSupport_iff.mp hs
    have hYs : Y s = F (WithLp.toLp 2 (fun i ↦ Real.log (s i) / Real.log R)) := by
      rw [hYval s, if_pos ⟨hs'.2.2, hs'.2.1⟩]
    by_cases hds : ∀ i, d i ∣ s i
    · rw [if_pos hds, if_pos hds, hYs]
      ring
    · rw [if_neg hds, if_neg hds]
  rw [← key, lToY_yToL]
  by_cases hsf : ∀ i, Squarefree (r i)
  · rw [if_pos hsf]; exact hYval r
  · rw [if_neg hsf]
    exact (if_neg fun h ↦ hsf (coord_squarefree r h.1)).symm

open Finset in
/-- Recovery direction of the Maynard--Tao change of variables. Fix an integer `k ≥ 2` and a
truncation parameter `R > 0`. For `F: EuclideanSpace ℝ (Fin k) → ℝ` smooth and supported on the
change of variables `y` applied to the sieve weight
`l₀ = PrimeGaps.l₀ R W (F ∘ WithLp.toLp 2)` returns the values of `F` sampled at the
lattice points `WithLp.toLp 2 (log r_1 / log R,..., log r_k / log R)` on the squarefree
tuples coprime to `W`, and `0` elsewhere. -/
@[pg_tag "bg246" "lem_smooth_y"]
theorem y_from_lambda
    {k W : ℕ} {R : ℝ} (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk : 2 ≤ k) (hR : 0 < R)
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : Function.support F ⊆ 𝓡 k)
    (r : Fin k → ℕ) :
    lToY (l₀ R W (fun x ↦ F (WithLp.toLp 2 x))) r =
      if Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W then
        F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log R))
      else 0 :=
  lToY_l₀_apply F (by omega) hR hF_smooth.continuous hF_supp r

end PrimeGaps

namespace PrimeGaps




end PrimeGaps

namespace PrimeGaps


end PrimeGaps
