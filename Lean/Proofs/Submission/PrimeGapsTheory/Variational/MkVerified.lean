/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.Analysis.IntegralOperators
public import Submission.PrimeGapsTheory.Variational.Integration.Simplex
public import Submission.PrimeGapsTheory.Variational.SmoothApprox

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Integral formulas for the variational operators

Expresses the norm and marginal quadratic forms of polynomial functions as simplex integrals.

## Main results

* `powerSumListMoment_integral`: Evaluates products of arbitrary power sums.
* `lem_Ik_quadratic_I`: Evaluates the norm quadratic form of a polynomial.
* `J_toLp_eq_iterated`: Expresses a marginal quadratic form as an iterated integral.
-/

@[expose] public section

open scoped ENNReal
open scoped Nat

open scoped PrimeGaps RealInnerProductSpace
open MeasureTheory EuclideanSpace

namespace PrimeGaps









/-- The squared `L²` norm equals the integral of the square. -/
theorem I_toLp_eq (k : ℕ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (𝓡 k))) :
    ‖hF.toLp F‖ ^ 2 = ∫ x in 𝓡 k, (F x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with a ha
  rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]



/-- Coordinate reassembly: `finIsolateEquivProd⁻¹ (y, t)` re-inserts the isolated coordinate `t 0`
at position `m`, giving `Fin.insertNth m (t 0) y`.
-/
theorem symm_finIsolate_apply (n : ℕ) (m : Fin (n + 1))
    (y : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin 1)) :
    ((finIsolateEquivProd ℝ m).symm (y, t)) = WithLp.toLp 2 (m.insertNth (t 0) (fun j ↦ y j)) := by
  have hinl : ∀ s : Fin n, (Fin.finIsolateEquivSum m).symm (Sum.inl s) = m.succAbove s := by
    intro s
    apply Fin.ext
    simp only [Fin.finIsolateEquivSum, Equiv.coe_fn_symm_mk, Sum.elim_inl, Fin.succAbove,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
  have hinr : (Fin.finIsolateEquivSum m).symm (Sum.inr 0) = m := by
    simp only [Fin.finIsolateEquivSum, Equiv.coe_fn_symm_mk, Sum.elim_inr, Matrix.cons_val_zero]
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp only [finIsolateEquivProd, EuclideanSpace.sumEquivProd,
    ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  ext s
  all_goals simp only [WithLp.prodContinuousLinearEquiv_apply,
    PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, WithLp.ofLp_toLp]
  · rw [hinl s, Fin.insertNth_apply_succAbove]
  · obtain rfl : s = 0 := Subsingleton.elim s 0
    rw [hinr, Fin.insertNth_apply_same]

/-- Concrete coefficient function of `Lp.integralLeftCLM`. -/
theorem coeFn_integralLeftCLM {p : ℝ≥0∞} {E α β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace α] [MeasurableSpace β]
    {mu : Measure α} {nu : Measure β} [SFinite nu] [Fact (1 ≤ p)]
    {S : Set (α × β)} (hMS : MeasurableSet S) (hS : EssFiniteSnd S mu nu)
    (f : Lp E p ((mu.prod nu).restrict S)) :
    Lp.integralLeftCLM hMS hS f =ᵐ[mu] fun x ↦ ∫ y, S.indicator f (x, y) ∂nu :=
  MemLp.coeFn_toLp (memLp_integral_left hMS hS Fact.out (Lp.memLp f))

/-- Concrete coefficient function of `Lp.integralVarCLM`. -/
theorem coeFn_integralVarCLM {k : ℕ} (m : Fin k) {S : Set (EuclideanSpace ℝ (Fin k))}
    (hMS : MeasurableSet S)
    (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume)
    (f : Lp ℝ 2 (volume.restrict S)) :
    Lp.integralVarCLM m hMS hS f =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin (k - 1)) ↦
      ∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' S).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume := by
  have hf : MeasurePreserving (finIsolateEquivProd ℝ m).symm
      (volume.restrict (finIsolateEquivProd ℝ m '' S)) (volume.restrict S) := by
    have h := (measurePreserving_symm_finIsolateEquivProd m).restrict_preimage hMS
    rwa [← (finIsolateEquivProd ℝ m).image_eq_preimage_symm] at h
  set g := (Lp.compMeasurePreservingₗᵢ ℝ _ hf).toContinuousLinearMap f with hg
  have himg : MeasurableSet (finIsolateEquivProd ℝ m '' S) :=
    (finIsolateEquivProd ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hMS
  have hstep1 : Lp.integralVarCLM m hMS hS f = Lp.integralLeftCLM himg hS g := rfl
  rw [Filter.EventuallyEq, hstep1]
  have h1 := coeFn_integralLeftCLM himg hS g
  have h2 : (g : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (finIsolateEquivProd ℝ m '' S)]
        fun z ↦ f ((finIsolateEquivProd ℝ m).symm z) :=
    Lp.coeFn_compMeasurePreserving f hf
  have h3 : (finIsolateEquivProd ℝ m '' S).indicator (g : _ → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)))]
        (finIsolateEquivProd ℝ m '' S).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) := by
    filter_upwards [(ae_restrict_iff' himg).mp h2] with z hz
    by_cases hzS : z ∈ finIsolateEquivProd ℝ m '' S
    · simp [Set.indicator_of_mem hzS, hz hzS]
    · simp [Set.indicator_of_notMem hzS]
  filter_upwards [h1, Measure.ae_ae_of_ae_prod h3] with y hy hfiber
  rw [hy]
  exact integral_congr_ae hfiber

/-- The marginal functional `J m f` as an explicit iterated integral. -/
theorem J_marginal {k : ℕ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡 k))) :
    PrimeGaps.J m f = ∫ y : EuclideanSpace ℝ (Fin (k - 1)), (∫ t : EuclideanSpace ℝ (Fin 1),
        (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume) ^ 2 ∂volume := by
  rw [PrimeGaps.J_apply, PrimeGaps.JBilinCLM, EuclideanSpace.tonelliBilinCLM]
  simp only [ContinuousLinearMap.bilinearComp_apply, coe_innerSL_apply]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_integralVarCLM m
    (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
    (.of_isCompact (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1))) f] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, ← sq]

/-- The marginal of a `toLp` witness equals its explicit iterated integral. -/
theorem J_marginal_toLp {k : ℕ} (m : Fin k) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (𝓡 k))) :
    PrimeGaps.J m (hF.toLp F) = ∫ y : EuclideanSpace ℝ (Fin (k - 1)),
      (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume) ^ 2 ∂volume := by
  rw [J_marginal]
  have hf : MeasurePreserving (finIsolateEquivProd ℝ m).symm
      (volume.restrict (finIsolateEquivProd ℝ m '' (𝓡 k))) (volume.restrict (𝓡 k)) := by
    have h := (measurePreserving_symm_finIsolateEquivProd m).restrict_preimage
      (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
    rwa [← (finIsolateEquivProd ℝ m).image_eq_preimage_symm] at h
  have himg : MeasurableSet (finIsolateEquivProd ℝ m '' (𝓡 k)) :=
    (finIsolateEquivProd ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
  have h3 : (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
        (fun z ↦ (hF.toLp F : EuclideanSpace ℝ (Fin k) → ℝ) ((finIsolateEquivProd ℝ m).symm z))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)))]
        (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z)) := by
    have hae : (fun z ↦ (hF.toLp F : _ → ℝ) ((finIsolateEquivProd ℝ m).symm z))
        =ᵐ[volume.restrict (finIsolateEquivProd ℝ m '' (𝓡 k))]
          fun z ↦ F ((finIsolateEquivProd ℝ m).symm z) :=
      hf.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    filter_upwards [(ae_restrict_iff' himg).mp hae] with z hz
    by_cases hzS : z ∈ finIsolateEquivProd ℝ m '' (𝓡 k)
    · simp [Set.indicator_of_mem hzS, hz hzS]
    · simp [Set.indicator_of_notMem hzS]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with y hfiber
  rw [integral_congr_ae hfiber]

/-- Integration over `EuclideanSpace ℝ (Fin 1)` agrees with integration over `ℝ`. -/
theorem integral_ES1 (G : ℝ → ℝ) : ∫ t : EuclideanSpace ℝ (Fin 1), G (t 0) = ∫ s : ℝ, G s := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding (fun t ↦ G (t 0)),
    ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding G]
  rfl

/-- `∑ i, (m.insertNth s g) i = s + ∑ j, g j`. -/
theorem insertNth_sum (n : ℕ) (m : Fin (n + 1)) (s : ℝ) (g : Fin n → ℝ) :
    ∑ i, (m.insertNth s g) i = s + ∑ j, g j := by
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Membership in the image of `𝓡 k` under `finIsolateEquivProd ℝ m` is membership of the preimage
under the inverse equivalence. -/
theorem mem_image_R_iff {k : ℕ} (m : Fin k)
    (z : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)) :
    z ∈ finIsolateEquivProd ℝ m '' (𝓡 k) ↔ (finIsolateEquivProd ℝ m).symm z ∈ 𝓡 k := by
  rw [(finIsolateEquivProd ℝ m).image_eq_preimage_symm, Set.mem_preimage]

/-- The inner marginal at an admissible point equals its interval integral. -/
theorem inner_pointwise (n : ℕ) (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1 - 1))) (hP : ∀ j, 0 ≤ y j) :
    (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) =
      ∫ s in Set.Icc 0 (1 - ∑ j, y j), F (m.insertNth s (fun j ↦ y j)) := by
  have hint : ∀ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t) =
        (Set.Icc (0 : ℝ) (1 - ∑ j, y j)).indicator
            (fun s ↦ F (m.insertNth s (fun j ↦ y j))) (t 0) := by
    intro t
    have hval : F (((finIsolateEquivProd ℝ m).symm (y, t)).ofLp) =
        F (m.insertNth (t 0) (fun j ↦ y j)) := by
      rw [symm_finIsolate_apply]
    have hRiff : (finIsolateEquivProd ℝ m).symm (y, t) ∈ 𝓡 (n + 1) ↔
        (0 ≤ t 0 ∧ t 0 + ∑ j, y j ≤ 1) := by
      rw [symm_finIsolate_apply, EuclideanSpace.mem_scaledStdSimplex_iff]
      simp only []
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨by have := h0 m; rwa [Fin.insertNth_apply_same] at this,
               by rwa [insertNth_sum] at h1⟩
      · rintro ⟨ht, hsum⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.succAboveCases m ?_ ?_ i
          · rwa [Fin.insertNth_apply_same]
          · intro j; rw [Fin.insertNth_apply_succAbove]; exact hP j
        · rw [insertNth_sum]; exact hsum
    by_cases hc : t 0 ∈ Set.Icc (0 : ℝ) (1 - ∑ j, y j)
    · have hmem : (y, t) ∈ finIsolateEquivProd ℝ m '' (𝓡 (n + 1)) :=
        (mem_image_R_iff m (y, t)).mpr (hRiff.mpr ⟨hc.1, by linarith [hc.2]⟩)
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hc, hval]
    · have hnmem : (y, t) ∉ finIsolateEquivProd ℝ m '' (𝓡 (n + 1)) := by
        rw [mem_image_R_iff]
        exact fun hR ↦ hc ⟨(hRiff.mp hR).1, by linarith [(hRiff.mp hR).2]⟩
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hc]
  simp_rw [hint]
  rw [integral_ES1 (fun s ↦ (Set.Icc (0 : ℝ) (1 - ∑ j, y j)).indicator
        (fun s ↦ F (m.insertNth s (fun j ↦ y j))) s),
    MeasureTheory.integral_indicator measurableSet_Icc]

/-- At a non-admissible point (some coordinate negative), the inner marginal vanishes. -/
theorem inner_zero (n : ℕ) (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1 - 1))) (hnP : ¬ ∀ j, 0 ≤ y j) :
    (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) = 0 := by
  have h0 : ∀ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
        (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t) = 0 := by
    intro t
    rw [Set.indicator_of_notMem]
    rw [mem_image_R_iff, symm_finIsolate_apply, EuclideanSpace.mem_scaledStdSimplex_iff]
    rintro ⟨hall, -⟩
    apply hnP
    intro j
    have := hall (m.succAbove j)
    rwa [WithLp.ofLp_toLp, Fin.insertNth_apply_succAbove] at this
  simp only [h0, integral_zero]

/-- The marginal of a `toLp` witness equals the squared iterated integral over `𝓡 n` and the
admissible coordinate interval. -/
theorem J_toLp_eq_iterated (n : ℕ) (m : Fin (n + 1)) (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hmem : MemLp G 2 (volume.restrict (𝓡 (n + 1)))) :
    PrimeGaps.J m (hmem.toLp _) = ∫ t in 𝓡 (n + 1 - 1),
          (∫ s in Set.Icc (0 : ℝ) (1 - ∑ i, t i), G (insertLp m s t)) ^ 2 := by
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ G (WithLp.toLp 2 x) with hFdef
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin (n + 1 - 1)), (∫ t : EuclideanSpace ℝ (Fin 1),
          (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
            (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) ^ 2 =
        (𝓡 (n + 1 - 1)).indicator
            (fun t ↦ (∫ s in Set.Icc (0 : ℝ) (1 - ∑ i, t i), G (insertLp m s t)) ^ 2) y := by
    intro y
    by_cases hP : ∀ j, 0 ≤ y j
    · rw [inner_pointwise n m F y hP]
      by_cases hsum : ∑ i, y i ≤ 1
      · have hymem : y ∈ 𝓡 (n + 1 - 1) := by
          exact ⟨hP, hsum⟩
        rw [Set.indicator_of_mem hymem]
        congr 1
      · have hnot : y ∉ 𝓡 (n + 1 - 1) := by
          intro h; exact hsum h.2
        rw [Set.indicator_of_notMem hnot, Set.Icc_eq_empty (by linarith [not_le.mp hsum])]
        simp
    · rw [inner_zero n m F y hP]
      have hnot : y ∉ 𝓡 (n + 1 - 1) := by
        intro h; exact hP h.1
      rw [Set.indicator_of_notMem hnot]
      simp
  have hmeas : MeasurableSet (𝓡 (n + 1 - 1)) :=
    (EuclideanSpace.isClosed_scaledStdSimplex (k := n) (s := 1)).measurableSet
  rw [J_marginal_toLp]
  have hidx : (fun z : EuclideanSpace ℝ (Fin (n + 1 - 1)) × EuclideanSpace ℝ (Fin 1) ↦
        G ((finIsolateEquivProd ℝ m).symm z)) =
      (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) := by
    funext z
    simp only [hFdef, WithLp.toLp_ofLp]
  rw [hidx, ← MeasureTheory.integral_indicator hmeas]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

end PrimeGaps
