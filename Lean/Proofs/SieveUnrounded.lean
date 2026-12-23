module
public import SieveGamma
public import QuarterCredit
public import FirstMultiplier

@[expose] public section


/-! Use the intermediate inequalities of Ibarra §§7,10 and Wei's
rational four-slot bound. These are analytic inputs, stated separately
from the new comparisons. Nothing here assumes a modified sieve. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real Finset Filter
open scoped Topology
noncomputable section

open PrimeWindows.Triple

def upper : ℝ :=
  exp (-eulerMascheroniConstant)/5 * (27.4829+0.016609302+5.81637*0.195422655864)
  - 2/5 * (0.02495757+0.038429937+0.008069424) + 1/10^10

def K : ℝ := 3929839217556685433665497/2^80

def oldSum : ℝ := (8337051620707+5349821530481+2*859881176117)/10^15

structure Cited : Prop where
  twin : CountLimit upper
  start : ChenInput
  mass : MassInput
  sum12 : Price r12 3.26566 (8337051620707/10^15)
  sum13 : Price r13 3.26566 (5349821530481/10^15)
  sum14 : Price r14 3.26566 (859881176117/10^15)
  strip : StripPrice 3 4 K

theorem cap : upper < 3.187025929 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg, one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  unfold upper
  linarith only [l]

theorem twin (h : Cited) : CountLimit 3.187025929 := by
  intro ε p
  filter_upwards [h.twin ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (add_le_add cap.le le_rfl) (forecast_ge x))

theorem sums (h : Cited) : Cost 3.26566 oldSum := by
  rw [show oldSum = 8337051620707/10^15+5349821530481/10^15+
    2*(859881176117/10^15) by norm_num [oldSum]]
  exact PrimeWindows.Triple.combine h.sum12 h.sum13 h.sum14

theorem chen (h : Cited) : LargePool 1.28061615562 :=
  lower h.start h.mass (sums h) (by norm_num) (by norm_num [subtotal,oldSum])

theorem usable (h : Cited) : SmallPool 0.345451835 :=
  PairBand.pool_bound (chen h) h.strip (by norm_num [K]; linarith only [ratio34])

def cited (h : Cited) : Policy :=
  ⟨3.187025929,1.28061615562,0.345451835,K,twin h,chen h,usable h,h.strip⟩

theorem retain (h : Cited) (ps : List Policy) :
    ((cited h).addAll ps).Better (cited h) := Policy.improves _ _

theorem change (x y : ℕ) (ε : ℝ) :
    allowance 3.187025929 0.345451835 ε x y - allowance 3.18703 0.345435 ε x y =
    0.000016835*forecast x + 0.000004071*forecast y := by
  unfold allowance
  ring

theorem bridge (h : Cited) {ε : ℝ} (pos : 0 < ε)
    (need : QuarterBudget 3.187025929 0.345451835 ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve_quarter (twin h) (usable h) pos need

set_option exponentiation.threshold 8192 in
theorem scale {y : ℕ} (big : 2^4096 ≤ y) :
    (∀ m, 1 ≤ m → m < 10 → balanceAt 3.187025929 0.345451835 y m ≤ 0) ∧
    0.260*forecast y < balanceAt 3.187025929 0.345451835 y 10 := by
  have b := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  constructor
  · intro m hm lo
    apply short_scale b hm (by norm_num)
    have u : (m:ℝ) ≤ 9 := by exact_mod_cast show m ≤ 9 by omega
    linarith only [u]
  · have u := rate16 big (by decide : 1 ≤ 10) (by decide)
    norm_num at u
    unfold balanceAt allowance
    linarith only [u,forecast_gt b]

set_option maxHeartbeats 1600000 in
theorem finer_log : log (10000000/6743861) < 0.393952484 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  norm_num [sum_range_succ,Nat.factorial]

theorem narrower (h : Cited) (b : StripPrice 6743861 10000000 K) :
    Supply 6743861 10000000 0.000000011 := by
  apply excluded_transfer (chen h) b
  norm_num [K]
  linarith only [finer_log]

#print axioms cap
#print axioms cited
#print axioms bridge
#print axioms narrower

end
end PrimeWindows.Benchmark.SieveDigits
