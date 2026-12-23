module
public import PoleZeros
public import PoleRamp

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Filter Topology

/-- Upper estimate for the half-scale weight sum in the principal term.
The normalization here is the true constant b, not its lower bound. -/
def halfCap (b t : ℝ) := (b/4) * (U+t-s+r*exp (-t/8))
def polar (b : ℝ) (G : ℝ → ℝ) (t : ℝ) :=
  2*delta*(16/b^2)*cut t * ((1+eps*exp (-t/8))/(U+t)^3) * G t
def minB : ℝ := delta/C

theorem principal {b t : ℝ} {G : ℝ → ℝ}
    (hb : minB ≤ b) (ht : 0 ≤ t) (hg : G t ≤ halfCap b t) :
    polar b G t ≤ 8*C*discounted t := by
  have hc : 0 < C := by norm_num [C]
  have hd : 0 < delta := by norm_num [delta]
  have hp : 0 < b := lt_of_lt_of_le (by unfold minB; positivity) hb
  have hu : 0 < U+t := add_pos_of_pos_of_nonneg U0 ht
  have he : 0 < eps := by norm_num [eps]
  have hl : 0 ≤ cut t := cutoff_nonneg _
  have hm : 0 < U+t-s := by norm_num [U,s]; linarith
  have hr : 0 < r := by norm_num [r]
  have pv : 0 ≤ discounted t := by unfold discounted factor; positivity
  have coef : delta/b ≤ C := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hb)
  unfold polar
  apply (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ 2*delta*(16/b^2)*cut t*((1+eps*exp (-t/8))/(U+t)^3))).trans
  calc
    _ = 8*(delta/b)*discounted t := by
      unfold halfCap discounted factor
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef (by norm_num)) pv

theorem principal_integral {b L : ℝ} {G : ℝ → ℝ}
    (hb : minB ≤ b) (hl : h ≤ L)
    (g : ∀ t, 0 ≤ t → G t ≤ halfCap b t)
    (ok : IntervalIntegrable (polar b G) volume 0 L) :
    (∫ t in (0:ℝ)..L, polar b G t) < 0.2294533693877 := by
  have u := h0.le.trans hl
  have c : ContinuousOn discounted (Icc 0 L) := (cutcont.continuousOn.mul fcont)
  have j : IntervalIntegrable (fun t => 8*C*discounted t) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc u (continuousOn_const.mul c)
  apply lt_of_le_of_lt (intervalIntegral.integral_mono_on u ok j
    (fun t ht => principal hb ht.1 (g t ht.1)))
  rw [intervalIntegral.integral_const_mul]
  exact pole_bound hl

/-- A zero sum, the two weighted square sums, and the estimate from
the explicit formula. The phase and the weight are shared by the two sums.
The finite integrals may approach the pole term through arbitrary cutoffs. -/
structure Spectral (b T : ℝ) where
  A : ℝ
  B : ℝ
  Z : ℂ
  G : ℝ → ℝ
  entries : ℕ → Entry
  first : HasSum (fun i => (entries i).left) A
  second : HasSum (fun i => (entries i).right) B
  sum : HasSum (fun i => (entries i).z) Z
  boundA : A ≤ capA
  boundB : B ≤ capB
  half : ∀ t, 0 ≤ t → G t ≤ halfCap b t
  formula : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, h ≤ L ∧
    IntervalIntegrable (polar b G) volume 0 L ∧
    T ≤ (∫ t in (0:ℝ)..L, polar b G t) + budget * ‖Z‖ + ε

theorem analytic {b T : ℝ} (hb : minB ≤ b) (w : Spectral b T) :
    T ≤ 0.23443714806741 := by
  have a := zero_bound w.entries w.first w.second w.sum w.boundA w.boundB
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,l,c,v⟩ := w.formula ε hε
  linarith only [v,a,principal_integral hb l w.half c]

#print axioms principal_integral
#print axioms analytic

end
end PrimeWindows.Brun.Pole
