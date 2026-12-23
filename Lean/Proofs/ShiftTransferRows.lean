module
public import ShiftBands

@[expose] public section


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




