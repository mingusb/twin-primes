import ShiftBands

namespace Calculator.TwinCharge
open Filter Finset Real PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.SieveDigits PrimeWindows.Benchmark.Overlap
noncomputable section
set_option maxHeartbeats 2400000


/-! Express E20 using four component sums. None of these propositions
states an upper bound on the number of twin primes. -/
open scoped Interval
set_option maxRecDepth 3750
attribute [local irreducible] trial

def base : ℝ :=
  exp (-eulerMascheroniConstant)*(27.4829+0.016609302) -
    2*(0.02495757+0.008069424) + 5/10^10
def normal : ℝ :=
  ∫ t in (0.24589:ℝ)..0.264, log ((PairBand.R t-0.12313)/0.12313)/(t * PairBand.R t)
def mass : ℝ := 0.195422655864

def up (s : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, s x ≤ (p+ε)*forecast x
def down (s : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (p-ε)*forecast x ≤ s x

def prior := up (fun x => signed (trial x).orig x) base
def removed := down (fun x => (trial x).singles x) (2*normal)
def restored (j : ℝ) := up (fun x => (trial x).pairs x) (2*(normal-area-j))
def switchedPrice (k : ℝ) := up (fun x => payment (trial x).next x) (k*mass)

theorem added_bound {j : ℝ} (b : prior) (s : removed) (r : restored j) :
    up (fun x => signed (trial x).next x) (base-2*(area+j)) := by
  intro ε ep
  have p : 0 < ε/3 := by positivity
  filter_upwards [b _ p, s _ p, r _ p] with x b0 s0 r0
  rw [Change.separate]
  linarith only [b0,s0,r0]

theorem four {j k : ℝ} (b : prior) (s : removed) (r : restored j)
    (w : switchedPrice k) : CountLimit (Overlap.cap k j) := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/2 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,added_bound b s r ε h,w ε h,eventually_ge_atTop 1] with x m t v u
  have c := cover (trial x).next x
  rw [last x u] at c
  unfold Overlap.cap
  unfold base at t
  unfold mass at v
  linarith only [m,t,v,c,mul_nonneg h.le (forecast_ge x)]

theorem target (b : prior) (s : removed) (r : restored PairBand.saving)
    (w : switchedPrice K) : CountLimit 3.185801583783774282 :=
  PairPrice.transfer (four b s r w)

#print axioms target
