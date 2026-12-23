module
public import LiveValues

@[expose] public section


namespace Calculator.LiveValues
open Real Filter PrimeWindows PrimeWindows.Regions PrimeWindows.Triple
open PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap SieveDigits SharpRows
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- Interface to every setting of the two credit sliders. The number
entered on each slider is itself the saving in the required estimate. -/
theorem parametric {res : ℕ → ℝ} {k c j l : ℝ} (a : Before res) (b : After res c)
    (h : Ordinary) (q : Cost k j) (pos : 0 ≤ k) (le : l ≤ livePool k c j) :
    LargePool l := by
  have room : 4*l < Marked.rest+c-onePrice-(k*total-j) := by
    have y := mul_le_mul_of_nonneg_left PatternMass.exact_total.le pos
    norm_num [Marked.rest,subtotal]
    unfold livePool at le
    linarith only [y,le,head]
  let η := (Marked.rest+c-onePrice-(k*total-j)-4*l)/4
  have e : 0 < η := by unfold η; linarith only [room]
  have gap : 4*l ≤ (Marked.rest+0.245969-η) - (0.245969-c+η)
        - (onePrice+η) - (k*total-j+η) := by
    unfold η
    linarith only
  filter_upwards [a η e,b η e,h η e,q η e] with x w p s t
  have z := mul_le_mul_of_nonneg_right gap (forecast_ge x)
  rw [sub_mul,sub_mul,sub_mul] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  exact z.trans (by linear_combination w+p+s+t)

theorem pooled {res : ℕ → ℝ} (a : Before res) (b : After res liveC)
    (h : Ordinary) (q : Cost K liveJ) : LargePool 1.288268806639960 :=
  parametric a b h q (by norm_num [K]) values.1

theorem wider (l : LargePool 1.288268806639960) (fee : StripPrice 3 4 K) :
    SmallPool 0.35310448789840 := by
  apply certified_floor l fee
  norm_num [debitHi]


theorem narrow (l : LargePool 1.288268806639960) (fee : StripPrice 3372 5000 K) :
    Supply 3372 5000 0.00771966485563 := by
  apply excluded_transfer l fee
  push_cast
  linarith only [strip_room]

theorem joint {res : ℕ → ℝ} (a : Before res) (b : After res liveC)
    (h : Ordinary) (q : Cost K liveJ) (f : StripPrice 3 4 K) (g : StripPrice 3372 5000 K) :
    LargePool 1.288268806639960 ∧ SmallPool 0.35310448789840 ∧
    Supply 3372 5000 0.00771966485563 :=
  let w := pooled a b h q
  ⟨w,wider w f,narrow w g⟩

#print axioms joint
end
end Calculator.LiveValues
