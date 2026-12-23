import SiftReal

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- The two printed inputs suffice without separate upper bounds on the
half-price group or on the union. -/
theorem only_two {b d : ℝ} :
    ∀ᶠ X : ℕ in atTop,
    ((full X).card:ℝ) ≤ b*forecast X → Paired.gapAt X ≤ d*resolution X →
    (0.343248-(budget d+b)/2)*forecast X < (Soft.twins X).card := by
  filter_upwards [column_fixed d,first] with X e f
  intro a z
  have h := e z
  rw [split_count] at h
  rw [split,tax] at f
  unfold budget
  linarith only [a,f,h,Nat.cast_nonneg (α:=ℝ) (out X).card]

theorem printed :
    ∀ᶠ X : ℕ in atTop,
    ((full X).card:ℝ) ≤ 0.2*forecast X → Paired.gapAt X ≤ 0.2*resolution X →
    0.0171757140285*forecast X < (Soft.twins X).card := by
  simpa only [show 0.343248-(budget 0.2+0.2)/2 = 0.0171757140285 by norm_num [budget]]
    using only_two (b:=0.2) (d:=0.2)

/-- Any strict upper estimate on the full two-factor count imposes
the same constraint on the discounted portion. -/
theorem necessary (g d : ℝ) :
    ∀ᶠ X : ℕ in atTop, g*forecast X ≤ gain X →
    Paired.gapAt X ≤ d*resolution X → g < budget d := by
  filter_upwards [column_fixed d,eventually_gt_atTop 1] with X h x
  intro e y
  specialize h y
  rw [←partition] at h
  exact lt_of_mul_lt_mul_right (by
    unfold budget
    linarith only [h,e,show 0 ≤ tax X by unfold tax; positivity]) (Moving.positive x).le

/-- Each fixed scale and finite truncation supplies a strict cap.
They can be used together whenever the proposed bounds hold together. -/
def columnCap (a d : ℝ) (j : ℕ) := 2*d/a - Composite.lower a 0 j

theorem feed {a : ℝ} (p : 0 < a) (d : ℝ) (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, Composite.drop a X ≤ d*resolution X →
      ((countAt X 1):ℝ) < columnCap a d j * forecast X :=
  whole_column p (Composite.inside j p 0) d

theorem list (R : Finset (ℝ × ℝ × ℕ)) (s : R.Nonempty)
    (p : ∀ i ∈ R, 0 < i.1) :
    ∀ᶠ X : ℕ in atTop, (∀ i ∈ R, Composite.drop i.1 X ≤ i.2.1*resolution X) →
    ((countAt X 1):ℝ) < (R.inf' s (fun i => columnCap i.1 i.2.1 i.2.2))*forecast X := by
  obtain ⟨i,h,k⟩ := Finset.exists_mem_eq_inf' s (fun i => columnCap i.1 i.2.1 i.2.2)
  rw [k]
  filter_upwards [feed (p i h) i.2.1 i.2.2] with X u
  exact fun e => u (e i h)

theorem apply_list (R : Finset (ℝ × ℝ × ℕ)) (s : R.Nonempty)
    (p : ∀ i ∈ R, 0 < i.1) {b u n g y : ℝ}
    (c : clears b u n (R.inf' s (fun i => columnCap i.1 i.2.1 i.2.2)) g y) :
    ∀ᶠ X : ℕ in atTop, meets b u n X → g*forecast X ≤ gain X →
    (∀ i ∈ R, Composite.drop i.1 X ≤ i.2.1*resolution X) →
      y*forecast X < (Soft.twins X).card := by
  filter_upwards [list R s p,prime_count c] with X h f
  exact fun a b e => f ⟨a,b,h e⟩

#print axioms only_two
#print axioms printed
#print axioms necessary
#print axioms feed
#print axioms list
#print axioms apply_list
end
end GapTwo.Sift
