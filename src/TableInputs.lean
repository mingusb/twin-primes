import TriplePrice
import PairSource
import TailCancel
import Ticket4096
import GapPacked

/-! Connect the exact coefficients used in the paper to the general
framework. The first combination uses published estimates alone. The
second uses the two extra sieve arguments, with explicit inputs. -/
namespace PrimeWindows.Benchmark
open PairBand
noncomputable section

def citedPolicy (p : CountLimit 3.18703) (b : ChenIbarra) (w : WeiStrip) : Policy :=
  ⟨3.18703,1.2806,0.345435,3.250687,p,b,withWei b w,w⟩

structure Transfers : Prop where
  prior : FirstEight (base 0.016609302 0.02495757 0.008069424)
  single : OnePrime 0.038429937
  mass : SwitchedCost (5.81637/1.78107212) 0.195422655864
  two : Twofold
  ledger : Triple.ChenInput
  size : Triple.MassInput
  three : Triple.Three 3.246034
  price : StripPrice 3 4 3.246034

def proposed (h : Transfers) : Policy :=
  ⟨3.186442,1.28272,0.348894,3.246034,
    main_cited h.prior h.single h.mass h.two,
    Triple.all_three h.ledger h.size h.three,
    Triple.candidates h.ledger h.size h.three h.price,h.price⟩

theorem cited_goal (p : CountLimit 3.18703) (b : ChenIbarra) (w : WeiStrip)
    {ε : ℝ} (pos : 0 < ε) (need : RejectBudget 3.18703 0.345435 ε) :
    PaperLib.Nat.TwinPrimeConjecture := solve p (withWei b w) pos need

theorem proposed_goal (h : Transfers) {ε : ℝ} (pos : 0 < ε)
    (need : RejectBudget 3.186442 0.348894 ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve (proposed h).ceiling (proposed h).part pos need

def allowance (a c ε : ℝ) (x y : ℕ) := c*forecast x - (a+ε)*forecast y

theorem room_change (ε : ℝ) (x y : ℕ) :
    allowance 3.186442 0.348894 ε x y - allowance 3.18703 0.345435 ε x y =
      0.003459 * forecast x + 0.000588 * forecast y := by
  unfold allowance
  ring

theorem preserves {a c a' c' ε : ℝ} (ha : a' ≤ a) (hc : c ≤ c')
    (done : RejectBudget a c ε) : RejectBudget a' c' ε := by
  intro k
  obtain ⟨x,y,j,e,f,g,h,v⟩ := done k
  exact ⟨x,y,j,e,f,g,h,lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add_left ha ε) (forecast_ge y)))
    (v.trans_le (mul_le_mul_of_nonneg_right hc (forecast_ge x)))⟩

/-- A further published input for just one of the two uses of the
product estimate. The other price and its proof are unchanged. -/
def cross (h : Transfers) (q : StripPrice 3 4 3.236490787) : Policy :=
  ⟨3.186442,1.28272,0.351639,3.236490787,(proposed h).ceiling,(proposed h).full,
    Triple.both_prices h.ledger h.size h.three q,q⟩

theorem mixed (h : Transfers) (q : StripPrice 3 4 3.236490787) :
    (cross h q).Better (proposed h) :=
  ⟨le_rfl,le_rfl,by change (0.348894:ℝ) ≤ 0.351639; norm_num,
    by change (3.236490787:ℝ) ≤ 3.246034; norm_num⟩

#print axioms cited_goal
#print axioms proposed_goal
#print axioms room_change
#print axioms preserves
#print axioms mixed
end
end PrimeWindows.Benchmark
