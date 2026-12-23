module
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under the Apache 2.0 license as described in LICENSE.
The certificate-to-witness argument below adapts Gaps246.thm_dhl by
Axiom Math in PrimeGapsTheory/Gap246/Endgame/Main.lean. Modified here
to retain positivity for every eligible residue at every sufficiently
large scale. The conversion to Excess is specific to this project.
-/
public import Progressions
public import Submission.PrimeGaps.Bounded246

@[expose] public section


namespace PrimeWindows.Gap
open PrimeGaps Filter Finset Gaps246

/-- Keep the stronger intermediate conclusion of the 50-tuple proof. -/
theorem fromBV (bv : _root_.BombieriVinogradov) : Excess 50 := by
  intro h hadm
  obtain @⟨ε, hε0, hε1, ct⟩ := PrimeGaps.existsEpsCert50
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  let Q := PrimeGaps.gaps246CertificateRayleigh hε0 hε1 ct
  have hQ : 4 < Q := PrimeGaps.gaps246CertificateRayleigh_gt_four hε0 hε1 ct
  obtain ⟨θ, hθhalf, hθthr, hθε, hLDθ⟩ := lem_theta_bv bv (ε : ℝ) Q hεR hε1R hQ
  have hθ0 : 0 < θ := one_div_pos.mp
    (lt_trans (by linarith : (0 : ℝ) < 1 + (ε : ℝ)) hθε)
  have hθIoo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ0, by linarith⟩
  obtain ⟨F, hF, hFsupp, δ, hδ, _, hwit⟩ := lem_mollify hε0 hε1 ct θ hθthr hθε
  obtain ⟨L, ht⟩ := Gaps246.enlarged_S_positive (by norm_num) h hadm (ε : ℝ) hεR hε1R F
    hF hFsupp θ δ hθIoo hθhalf hLDθ hδ hθε 1 (by norm_num) (by simpa using hwit)
  filter_upwards [eventually_ge_atTop ⌈L⌉₊] with N hN
  intro v hv
  have hn : L ≤ (N : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hN)
  exact ⟨_, ht N hn v hv⟩


end PrimeWindows.Gap
