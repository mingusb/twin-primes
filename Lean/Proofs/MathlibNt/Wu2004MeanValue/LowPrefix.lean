module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanQuotientBounds
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowMovingPrefix

@[expose] public section


/-! Preserve the frozen SW prefix maximum when transporting to `N / a`.
No new Siegel--Walfisz input is assumed. -/

namespace Wu2004MeanValue
open Filter Finset
open AnalyticNumberTheory.LargeSieve
open AnalyticNumberTheory.LargeSieve.PanLow
open scoped Topology
noncomputable section

/-- Real logarithmic exponents, with every prefix below the common scale.
The constants precede the modulus, character, and independently chosen prefix. -/
theorem low_primePrefix_max (b s : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∃ M : ℕ, ∀ N ≥ M,
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log (N : ℝ) ^ b →
      ∀ χ : PrimitiveCharacter q, ∀ y ≤ N,
        ‖primePrefix χ.1 y‖ ≤ J * (N : ℝ) / Real.log (N : ℝ) ^ s := by
  obtain ⟨J, hJ, hSW⟩ := primePrefix_siegelWalfisz ⌈b⌉₊ ⌈s⌉₊
  refine ⟨J, hJ, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  apply eventually_atTop.mp
  filter_upwards [hSW, hlog, eventually_ge_atTop (2 : ℕ)] with N hS hL hN
  intro q hq hqb χ y hy
  have hq' : q ∈ Icc 2 (logConductorThreshold N ⌈b⌉₊) := by
    refine mem_Icc.mpr ⟨hq, Nat.le_floor ?_⟩
    exact hqb.trans (by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil b))
  refine (hS hN q hq' χ (primitiveCharacter_ne_one_of_two_le hq χ) y hy).trans ?_
  apply div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) s)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil s)



end
end Wu2004MeanValue
