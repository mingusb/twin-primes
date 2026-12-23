import SiftData
import SiftMinimum

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- Keep the portion of a semiprime's charge needed for the first
adjacent-count estimate. The rest is refundable. -/
def refund (r : ℝ) := r / ((1+r)*(2+r))
def discounted (a : ℝ) (X : ℕ) :=
  Composite.drop a X - refund (a / Drift.scale X) * gain X

theorem fraction {r : ℝ} (p : 0 < r) :
    0 < refund r ∧ refund r < r/2 ∧ r/2-3*r^2/4 < refund r := by
  have t : 0 < (1+r)*(2+r) := by positivity
  unfold refund
  refine ⟨by positivity, (div_lt_iff₀ t).mpr ?_, (lt_div_iff₀ t).mpr ?_⟩
  · nlinarith [sq_pos_of_pos p,show 0 < r^3 by positivity]
  · linarith only [show 0 < r^3 by positivity,show 0 < r^4 by positivity]

theorem accounting {a : ℝ} (p : 0 < a) {X : ℕ} (l : 0 < Drift.scale X) :
    let r := a/Drift.scale X
    (1+r)*(2+r)*discounted a X + r*gain X = (1+r)*(2+r)*Composite.drop a X := by
  dsimp
  rw [discounted,refund]
  have t : 0 < a/Drift.scale X := by positivity
  field_simp
  ring

theorem adjusted {a b c : ℝ} (p : 0 < a) (u : b < 0.34325 * Chen.full 0 a)
    (v : c < 0.34325 * Chen.generator 1 a) :
    ∀ᶠ X : ℕ in atTop,
    a/Drift.scale X * tax X + b*resolution X + (1+a/Drift.scale X)*(c*resolution X) <
      (1+a/Drift.scale X)*(2+a/Drift.scale X)*discounted a X := by
  filter_upwards [Composite.partners p u v,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h l
  rw [←partition,←accounting p l] at h
  linarith only [h]

theorem paid_back {a z : ℝ} (p : 0 < a) (h : z < Composite.allowance a 0.343248) :
    ∀ᶠ X : ℕ in atTop,
    z*forecast X - 2*Drift.scale X/a*discounted a X < (Soft.twins X).card := by
  obtain ⟨b,c,u,v,e⟩ := Composite.usable p h
  filter_upwards [adjusted p u v,first,e,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X t s g l x
  rw [split] at s
  exact sub_lt_iff_lt_add.mpr (Composite.algebra p l (Moving.positive x)
    (Nat.cast_nonneg _) s t g)

#print axioms fraction
#print axioms accounting
#print axioms adjusted
#print axioms paid_back
end
end GapTwo.Sift
