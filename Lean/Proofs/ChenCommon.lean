module
public import ChenRows
public import FanChoice

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues MeasureTheory
/-! A single switched coefficient pays for both the triples and the
deleted part of the switched six-factor integral. Its value need not
be bounded below. In particular 16/5 is just a unit of account. -/
def volume5 : ℝ := ∫ y in Fan.domain, Fan.mass y
def scaled (g : ℝ) := ∫ y in Fan.domain, g * Fan.mass y
def region (credit : ℝ) := credit / (16/5)
def crossing (k b : ℝ) := k-b/1.213997009798503
def priced (k b c : ℝ) := (9.0727893226 + k*(c/(16/5))-k*1.213997009798503+b)/4
def guarantee (k b c : ℝ) :=
  (9.0727893226-(k-b/1.213997009798503)*(1.213997009798503-c/(16/5)))/4

theorem shape : region liveC ≤ volume5 := by
  have w := Fan.gain
  unfold Fan.saving Fan.price at w
  rw [integral_const_mul] at w
  unfold region liveC volume5
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<16/5),mul_comm]
  exact w

theorem rescale {g : ℝ} (p : 0 ≤ g) : g * region liveC ≤ scaled g := by
  unfold scaled
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left shape p

theorem sharp (k b c : ℝ) :
    livePool k (crossing k b * region c) b = guarantee k b c ∧
    livePool (crossing k b) (crossing k b * region c) 0 = guarantee k b c := by
  unfold guarantee livePool crossing region
  constructor <;> ring

theorem left {k b c g : ℝ} (u : region c ≤ 1.213997009798503)
    (p : g ≤ crossing k b) :
    guarantee k b c ≤ livePool g (g * region c) 0 := by
  have h := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr u)
  unfold guarantee livePool
  unfold region crossing at *
  linarith only [h]

theorem right {k b c g : ℝ} (e : 0 ≤ c) (p : crossing k b ≤ g) :
    guarantee k b c ≤ livePool k (g * region c) b := by
  have g0 : 0 ≤ region c := by unfold region; positivity
  have w := mul_le_mul_of_nonneg_right p g0
  rw [← (sharp k b c).1]
  unfold livePool
  linarith only [w]

theorem uniform {g k b c : ℝ} (s : Rows) (ordinary : Ordinary)
    (p : 0 ≤ g) (hk : 0 ≤ k) (pos : 0 ≤ c) (le : c ≤ liveC)
    (complement : After extra (scaled g))
    (cheap : g ≤ crossing k b → Cost g 0)
    (usual : crossing k b < g → Cost k b) :
    LargePool (guarantee k b c) := by
  have a := before (signed_estimate s)
  have t : region c ≤ region liveC := div_le_div_of_nonneg_right le (by norm_num)
  have L := (mul_le_mul_of_nonneg_left t p).trans (rescale p)
  rcases le_or_gt g (crossing k b) with h|h
  · apply parametric a complement ordinary (cheap h) p
    have u : region c ≤ 1.213997009798503 := t.trans (by norm_num [region,liveC])
    refine (left u h).trans ?_
    unfold livePool
    linarith only [L]
  · apply parametric a complement ordinary (usual h) hk
    refine (right pos h.le).trans ?_
    unfold livePool
    linarith only [L]

/-- A separate optimum for the two strips. If g declines, the smaller
saving on the deleted region is more than made up on excluded products. -/
theorem strip_optimum {g k c z : ℝ} (b : ℝ)
    (pos : 0 ≤ c) (big : region c/4 ≤ z) :
    priced k b c - k*z ≤ livePool k (g * region c) b - min g k*z := by
  have u : 0 ≤ region c := by unfold region; positivity
  change livePool k (k * region c) b - k*z ≤ _
  unfold livePool
  rcases le_total g k with a|a
  · rw [min_eq_left a]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr big)]
  · rw [min_eq_right a]
    linarith only [mul_le_mul_of_nonneg_right a u]

theorem strip_pool {g k b c z : ℝ} {a d : ℕ} (s : Rows) (ordinary : Ordinary)
    (p : 0 ≤ g) (hk : 0 ≤ k) (pos : 0 ≤ c) (le : c ≤ liveC)
    (complement : After extra (scaled g)) (q : Cost k b)
    (exclusion : StripPrice a d (min g k))
    (big : region c/4 ≤ log ((d:ℝ)/a)) (t : z < priced k b c - k*log ((d:ℝ)/a)) :
    Supply a d z := by
  have u : region c ≤ region liveC := div_le_div_of_nonneg_right le (by norm_num)
  have L := (mul_le_mul_of_nonneg_left u p).trans (rescale p)
  have m := parametric (before (signed_estimate s)) complement ordinary q hk
    (l:=livePool k (g * region c) b) (by unfold livePool; linarith only [L])
  exact excluded_transfer m exclusion (t.trans_le (strip_optimum b pos big))

#print axioms shape
#print axioms uniform
#print axioms strip_pool
end
end Calculator.ChenCharge
