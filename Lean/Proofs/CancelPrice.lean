module
public import CancelLevel
public import CancelMarked
public import SwitchPool

@[expose] public section


/-! The bound on the remainder is stated separately from the two
deductions. Neither a simplex integral nor a surplus on one integer
asserts that an asymptotic prime-distribution estimate holds. -/
namespace Calculator.Switching.More
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Filter Classical
open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def outside (x : ℕ) :=
  Coupon.positiveSum x - Coupon.count Coupon.Old x - Coupon.count Coupon.More x

theorem paid (x : ℕ) : ChenCharge.extra x ≤ outside x := by
  unfold outside
  linarith only [Coupon.charge x]

theorem by_cover {c : ℝ} (h : After outside c) : After ChenCharge.extra c := by
  intro e he
  filter_upwards [h _ he] with x a
  exact (paid x).trans a

open MeasureTheory
def added (g : ℝ) := ∫ y in Added.domain, g * Fan.mass y

def credit := scaled li + added li

theorem bonus : 3.26565567 * region 0.00076663600782 ≤ added li := by
  have p := Ceiling.price.1
  have h := Added.gain
  unfold Added.saving Fan.price at h
  rw [MeasureTheory.integral_const_mul] at h
  have u : region 0.00076663600782 ≤
      ∫ y in Added.domain, Fan.mass y := by
    unfold region
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16/5),mul_comm]
    exact h
  rw [added,MeasureTheory.integral_const_mul]
  exact mul_le_mul p.le u (by norm_num [region]) (le_trans (by norm_num) p.le)

theorem refund : 0.01782993646422 ≤ credit := by
  have k := add_le_add li_saving bonus
  apply le_trans _ k
  norm_num [region,liveC]

def price (v : ℝ) := onePrice + 0.245969 - credit + K*total - v

theorem admission {v : ℝ} (h : Ordinary) (r : After ChenCharge.extra credit)
    (q : Cost K v) : TwinCharge.up new21 (price v) := by
  intro e he
  have p : 0 < e/3 := by positivity
  filter_upwards [h _ p, r _ p, q _ p] with x a b c
  apply (comparison x).2.trans
  unfold price
  linarith only [a,b,c]

theorem cap (v : ℝ) : price v < 1.2767665074 + 0.245969 - 0.01782993646422 +
    K*1.213997009798503 - v := by
  have a := mul_le_mul_of_nonneg_left PatternMass.exact_total.le (show 0≤K by norm_num [K])
  unfold price
  linarith only [a,SharpRows.head,refund]

theorem enough {v m : ℝ} (s : ChenCharge.Rows) (h : Ordinary) (r : After ChenCharge.extra credit)
    (q : Cost K v) (e : 4*m ≤ 9.0727923226+0.01782993646422-K*1.213997009798503+v) :
    LargePool m :=
  pool_from_two (exact_signed s) (admission h r q) (by linarith only [e,cap v])



