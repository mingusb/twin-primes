import Aggregate

/-! Check the arithmetic of a route that does not need the marked
distribution extension. Distribution estimates are explicit premises. -/
namespace Calculator.Aggregate
open PrimeWindows.Benchmark Filter

namespace Price
abbrev Pt := ℚ × ℚ
abbrev Tri := Pt × Pt × Pt

def tiles (a : ℚ) : List Tri :=
  let A : Pt := (1/3,1/3)
  let B : Pt := (a,a)
  let C : Pt := (a,(1-a)/2)
  let D : Pt := (5/16,5/16)
  let E : Pt := (a,5/8-a)
  let F : Pt := (2/7,2/7)
  let G : Pt := (a,1-5*a/2)
  [(A,C,D),(E,D,C),(D,E,G),(D,F,G),(B,F,G)]

def mid (a b : Pt) : Pt := ((a.1+b.1)/2,(a.2+b.2)/2)

def quarter (t : Tri) : List Tri :=
  let (a,b,c) := t
  let d := mid a b
  let e := mid b c
  let f := mid c a
  [(a,d,f),(d,b,e),(f,e,c),(d,e,f)]

def atPrime (w : ℚ) := min (1-w) ((2+3*w)/5)

def weight (p : Pt) : ℚ :=
  let x := p.1
  let y := p.2
  let z := 1-x-y
  let d := max (atPrime x) (max (atPrime y) (atPrime z))
  2/(x*y*z*d)

def charge (t : Tri) : ℚ :=
  let (a,b,c) := t
  let area := |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| / 2
  area*(weight a + weight b + weight c)/3

def bill (ts : List Tri) := (ts.map charge).sum
def baseCoarse := bill (tiles (1/4))
def base20 := bill ((tiles (1/4)).flatMap quarter)
def marked5 := bill (tiles (4/15))

set_option maxHeartbeats 6000000 in
theorem exact : 500617695/10^9 < baseCoarse ∧ baseCoarse < 500617696/10^9 ∧
    494753035/10^9 < base20 ∧ base20 < 494753036/10^9 ∧
    308926107/10^9 < marked5 ∧ marked5 < 308926108/10^9 := by
  decide +kernel

theorem unmarked : 0.87960 < ShiftTest.lower := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1:ℝ)/8 < 1) 4
  rw [show ((1:ℝ)+1/8)/(1-1/8) = 9/7 by norm_num] at a
  norm_num [Finset.sum_range_succ] at a
  unfold ShiftTest.lower
  linarith only [a]

theorem baseCost : (base20:ℝ) < 0.494754 := by
  have h : base20 < 494754/1000000 := lt_trans exact.2.2.2.1 (by norm_num)
  have e : (base20:ℝ) < ((494754/1000000:ℚ):ℝ) := Rat.cast_lt.mpr h
  norm_num at e ⊢
  exact e

theorem markedCost : (marked5:ℝ) < 0.309 := by
  have h : marked5 < 309/1000 := lt_trans exact.2.2.2.2.2 (by norm_num)
  have e : (marked5:ℝ) < ((309/1000:ℚ):ℝ) := Rat.cast_lt.mpr h
  norm_num at e ⊢
  exact e

noncomputable def markedFloor : ℝ :=
  (7/2)*Real.log 3 - 4*Real.log 2 - 2*Real.log (6/5)

theorem marked : 0.7079 < markedFloor := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) 10
  rw [show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num] at a
  norm_num [Finset.sum_range_succ] at a
  have b : Real.log 2 < 0.6931472 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6931472) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have c : Real.log (6/5) < 0.1823216 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1823216) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  unfold markedFloor
  linarith only [a,b,c]

/-- Numerical sensitivity only. Add the three corrections in equation
(1.1) of Ratliff, doi:10.5281/zenodo.24441524. The theorem there treats
a different shift and cutoff. No transfer is assumed by the arithmetic. -/
noncomputable def stress : ℝ :=
  (7/2)*Real.log 3 - 4*Real.log 2 +
  50611868594133066/(2^60) + 93483774192088/(2^50) +
  2500908575633110047/(2^70)

set_option maxRecDepth 4096 in
theorem stress_lower : 1.20160 < stress := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) 12
  rw [show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num] at a
  norm_num [Finset.sum_range_succ] at a
  have b : Real.log 2 < 0.6931472 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6931472) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  norm_num [stress]
  linarith only [a,b]

end Price

/-- Estimates on the original populations. Each input has an explicit
epsilon. Positivity of the numerical margin is proved separately. -/
def survival (c : Nested.Cut) (h : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop,
    (h-ε)*forecast y ≤ (retained c y).card

def three (c : Nested.Cut) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop,
    (triples c y : ℝ) ≤ (d+ε)*forecast y

theorem thresholds {c : Nested.Cut} {H D h d : ℝ}
    (low : h < H) (high : D < d)
    (s : survival c H) (t : three c D) (u : StripPrice 99 101 4) :
    raw c h d 0.08001 := by
  have near : 4*Real.log (101/99) < 0.08001 := ShiftTest.coefficient
  filter_upwards [s (H-h) (sub_pos.mpr low), t (d-D) (sub_pos.mpr high),
    u _ (sub_pos.mpr near)] with y a b e
  simp only [Nat.cast_ofNat] at e
  rw [sub_sub_cancel] at a
  rw [add_sub_cancel] at b e
  exact ⟨a,b,e⟩

theorem through_base
    (s : survival Nested.base ShiftTest.lower)
    (t : three Nested.base Price.base20)
    (u : StripPrice 99 101 4)
    (f : share 0.79 0.0008) : PaperLib.Nat.TwinPrimeConjecture :=
  single79 (thresholds Price.unmarked Price.baseCost s t u) f

theorem through_marked
    (s : survival Nested.marked Price.markedFloor)
    (t : three Nested.marked Price.marked5)
    (u : StripPrice 99 101 4)
    (f : share 0.79 0) : PaperLib.Nat.TwinPrimeConjecture :=
  (original79 (thresholds Price.marked Price.markedCost s t u) f).2

set_option maxRecDepth 4096 in
/-- What would follow IF the adjusted survival estimate were available
for the positive shift and the same threshold as the triple count. -/
theorem trial8868
    (s : survival Nested.base Price.stress)
    (t : three Nested.base Price.base20)
    (u : StripPrice 99 101 4)
    (f : share 0.8868 0) : PaperLib.Nat.TwinPrimeConjecture :=
  sufficient (by norm_num) (thresholds Price.stress_lower Price.baseCost s t u) f (by norm_num)

/-- Keeping all unsigned estimates fixed, a failure of infinitude
forces a lasting, quantitative failure of the far-share estimate. -/
theorem obstruction {c : Nested.Cut} {h d n f E : ℝ} (hf : f ≤ 1)
    (counts : raw c h d n) (room : n+E < (1-f)*(h-d))
    (finite : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ k, ∀ j ≥ k, f*left j + E*forecast (endAt j) < far j := by
  have bad : ¬ share f E := fun z => finite (sufficient hf counts z room)
  unfold share at bad
  push Not at bad
  obtain ⟨k,hk⟩ := bad
  exact ⟨k,fun j hj => by linarith only [hk j hj]⟩

#print axioms trial8868
#print axioms through_base
#print axioms through_marked
#print axioms obstruction

#print axioms Price.exact
#print axioms Price.unmarked
#print axioms Price.baseCost
#print axioms Price.markedCost
end Calculator.Aggregate
