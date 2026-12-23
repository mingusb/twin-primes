import ClumpMix

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open GapTwo.Linear (component)

theorem crowd : ∀ᶠ X : ℕ in atTop, 4.39444915 * forecast X < (rough X 8).card := by
  have c : (4.39444915:ℝ) < Linear.credit 8 (1/2) := by
    rw [Linear.stated (by decide) (by decide)]
    norm_num
    linarith only [Real.log_three_gt_d9]
  filter_upwards [Linear.threshold (by omega) c,eventually_gt_atTop 1] with X e x
  exact (lt_div_iff₀ (Moving.positive x)).mp e

theorem mixed : ∀ᶠ X : ℕ in atTop,
    -0.6191 < 0.6431 * component X 3 0 + 0.3569 * component X 3 2 := by
  filter_upwards [crowd,ceiling,eventually_gt_atTop 1] with X t u x
  change -0.6191 < 0.6431 * (phase X 8 7 1 / forecast X) +
    0.3569 * (phase X 8 7 3 / forecast X)
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,lt_div_iff₀ (Moving.positive x)]
  linarith only [t,u,Moving.positive x,weighted x]

theorem one_free : ∀ᶠ X : ℕ in atTop, -0.6191 < max (component X 3 0) (component X 3 2) := by
  filter_upwards [mixed] with X q
  linarith only [q,le_max_left (component X 3 0) (component X 3 2),
    le_max_right (component X 3 0) (component X 3 2)]

def rest (X : ℕ) := 0.3569 * component X 3 0 + component X 3 1 + 0.6431 * component X 3 2

theorem interlock (X : ℕ) : Ladder.response X 3 =
    2*(0.6431 * component X 3 0 + 0.3569 * component X 3 2 + rest X)/7 := by
  rw [Linear.split,rest]
  norm_num [sum_range_succ,Ladder.slots]
  ring

theorem lift : ∀ᶠ X : ℕ in atTop,
    (rest X + 1.578124575) * 2 / 7 * forecast X < (Soft.twins X).card := by
  filter_upwards [mixed,Linear.three Linear.lower7,eventually_gt_atTop 1] with X a b h
  rw [interlock] at b
  rw [←lt_div_iff₀ (Moving.positive h)]
  linarith only [a,b]

theorem sufficient (u : ∀ N : ℕ, ∃ X ≥ N, -1.578124575 ≤ rest X) : Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp lift
  intro N
  obtain ⟨X,x,v⟩ := u (N+k+2)
  apply Screen.force (by omega : N ≤ X)
  have p : 0 < forecast X := Moving.positive (by omega)
  have q : 0 ≤ rest X + 1.578124575 := by linarith only [v]
  exact lt_of_le_of_lt (by positivity) (h X (by omega))

theorem pair :
    ∀ᶠ X : ℕ in atTop, -0.789 ≤ component X 3 1 →
      -0.789 ≤ min (component X 3 0) (component X 3 2) →
      0.00003559 * forecast X < (Soft.twins X).card := by
  filter_upwards [lift,eventually_gt_atTop 1] with X f x y t
  rw [le_min_iff] at t
  rw [rest] at f
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Moving.positive x).le) f
  linarith only [y,t.1,t.2]

#print axioms crowd
#print axioms mixed
#print axioms one_free
#print axioms interlock
#print axioms lift
#print axioms sufficient
#print axioms pair
end
end GapTwo.Clump
