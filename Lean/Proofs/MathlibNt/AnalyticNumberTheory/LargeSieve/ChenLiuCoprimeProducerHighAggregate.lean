module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerPerronAssembly

@[expose] public section


/-!
# The full high-conductor Pan source sum

The outer interval is open on the left and closed on the right. It is a
nonnegative majorant, not an identification, of a strictly truncated outer
modulus carrier. Conductor cells use the exact real radii; only complete
dyadic source blocks are separated by a triangle inequality.
-/

noncomputable section
open Classical Complex Finset Filter
open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

/-- Every high conductor belongs to an active cell with the exact real radius. -/
theorem mem_active_conductorCell {x q : ℕ} {B : ℝ}
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B)
    (hq : q ∈ Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊) :
    ∃ j ∈ range (Nat.log 2 x + 1),
      conductorRadius x B j ≤ upperConductor x B ∧
        q ∈ conductorCell (conductorRadius x B j) := by
  have hL := lowConductor_ge_one hx hB
  have hL0 : 0 ≤ lowConductor x B := zero_le_one.trans hL
  have hD0 : 0 ≤ upperConductor x B := by
    unfold upperConductor
    positivity
  obtain ⟨hql, hqu⟩ := mem_Ioc.mp hq
  have hql' : lowConductor x B < q := (Nat.floor_lt hL0).mp hql
  have hqu' : (q : ℝ) ≤ upperConductor x B := (Nat.le_floor_iff hD0).mp hqu
  have hxpos : 0 < x := source_pos_of_log hx
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hxpos
  have hsqrt : Real.sqrt (x : ℝ) ≤ x := by
    exact (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg x, by nlinarith only [hxone]⟩
  have hqx : (q : ℝ) ≤ x :=
    hqu'.trans ((upperConductor_le_sqrt hx hB).trans hsqrt)
  have hlast : (q : ℝ) ≤ 2 ^ (Nat.log 2 x + 1) * lowConductor x B := by
    have hp : (x : ℝ) < 2 ^ (Nat.log 2 x + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    exact hqx.trans (hp.le.trans
      (le_mul_of_one_le_right (by positivity) hL))
  have hex : ∃ j : ℕ, (q : ℝ) ≤ 2 ^ (j + 1) * lowConductor x B :=
    ⟨Nat.log 2 x, hlast⟩
  let j := Nat.find hex
  have hj : j ≤ Nat.log 2 x := Nat.find_min' hex hlast
  have hu : (q : ℝ) ≤ 2 * conductorRadius x B j := by
    simpa [j, conductorRadius, pow_succ, mul_assoc, mul_comm, mul_left_comm]
      using Nat.find_spec hex
  have hl : conductorRadius x B j < q := by
    cases hj0 : j with
    | zero => simpa [conductorRadius, hj0] using hql'
    | succ i =>
      have hi : i < Nat.find hex := by change i < j; omega
      have hn := Nat.find_min hex hi
      simpa [conductorRadius, hj0] using lt_of_not_ge hn
  refine ⟨j, mem_range.mpr (by omega), hl.le.trans hqu', ?_⟩
  exact (mem_conductorCell_iff
    (zero_le_one.trans (conductorRadius_ge_one j hx hB)) q).mpr ⟨hl, hu⟩

theorem source_depth_le {x A₁ A₂ : ℕ} (hA : A₂ ≤ x) :
    panDyadicDepth A₁ A₂ ≤ Nat.log 2 x + 1 := by
  exact Nat.add_le_add_right
    (Nat.log_mono_right ((Nat.div_le_self A₂ A₁).trans hA)) 1



theorem log_depth_le_three_log {x : ℕ} (hx : 4 ≤ Real.log x) :
    (Nat.log 2 x + 1 : ℝ) ≤ 3 * Real.log x := by
  have hxpos : 0 < x := source_pos_of_log (by linarith)
  have hp : (2 : ℝ) ^ Nat.log 2 x ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 hxpos.ne'
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 x) hp
  rw [Real.log_pow] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hn : (0 : ℝ) ≤ Nat.log 2 x := Nat.cast_nonneg _
  nlinarith


end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer
