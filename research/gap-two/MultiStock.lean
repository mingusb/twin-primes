import CompositeFloor

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

/-- A single sequence of integer tables. Neither the labels nor the
choice of prime starts will depend on the scale of the observation. -/
def whole (X : ℕ) (x : ℝ) := ⌊x*forecast X⌋₊
def rounded (X : ℕ) (x : ℝ) := ⌈x*forecast X⌉₊ + 1

def stock (X : ℕ) (x y : ℝ) : ℕ → ℕ
  | 0 => whole X x
  | 1 => rounded X y
  | i+2 => trimmed X 0 (i+1)

theorem rounding_up {X : ℕ} (h : 1<X) {x : ℝ} (p : 0 ≤ x) :
    (rounded X x:ℝ) < x*forecast X + 2 := by
  rw [rounded,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg p (Moving.positive h).le)]

theorem enough {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    ∀ᶠ X : ℕ in atTop, (whole X x:ℝ) + rounded X y ≤ request X 1 := by
  filter_upwards [long.eventually (eventually_ge_atTop 1),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),
    Drift.scale_limit.eventually (eventually_ge_atTop ((x+y+2)/0.34325))]
    with X u l b
  have w : 0 < Drift.scale X := zero_lt_one.trans l
  rw [resolution,one_le_div w] at u
  have a : 1 < forecast X := l.trans_le u
  have c := Nat.le_ceil (Profile.target X 1)
  simp only [Profile.target,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at c
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.34325)] at b
  have j := mul_le_mul_of_nonneg_right b (zero_lt_one.trans a).le
  have f := Nat.floor_le (mul_nonneg p (zero_lt_one.trans a).le)
  have g := Nat.ceil_lt_add_one (mul_nonneg q (zero_lt_one.trans a).le)
  rw [whole,rounded,Nat.cast_add,Nat.cast_one,request,Profile.target,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
  linarith only [f,g,c,a,j]

theorem stock_fits {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    ∀ᶠ X : ℕ in atTop, ∑ k ∈ range (depth X+1), stock X x y k ≤
    ∑ k ∈ range (depth X), request X k := by
  filter_upwards [enough p q,goes.eventually (eventually_gt_atTop 2),ordered 1] with X h g b
  have a := Profile.adjust (m:=0) g (fun _ => 1) b
  simp only [mul_one] at a
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_sum,Nat.cast_sum,sum_range_succ',stock]
  apply le_trans (b:=((∑ k ∈ range (depth X), (trimmed X 0 k:ℝ)) + rounded X y) + whole X x)
  · refine add_le_add_left ?_ _
    have z : (∑ k ∈ range (depth X), if k=0 then (rounded X y:ℝ) else 0) = rounded X y := by
      simp [show 0 < depth X by omega]
    rw [←z,←sum_add_distrib]
    apply sum_le_sum
    rintro (_|k) _
    · simp [stock]
    · simp [stock]
  linarith only [a,h]

#print axioms rounding_up
#print axioms enough
#print axioms stock_fits
end
end GapTwo.Multi
