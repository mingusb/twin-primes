module
public import TriplePrice
public import PairSource
public import TailCancel
public import Ticket4096
public import GapPacked

@[expose] public section


/-! Connect the exact coefficients used in the paper to the general
framework. The first combination uses published estimates alone. The
second uses the two extra sieve arguments, with explicit inputs. -/
namespace PrimeWindows.Benchmark
open PairBand
noncomputable section


structure Transfers : Prop where
  prior : FirstEight (base 0.016609302 0.02495757 0.008069424)
  single : OnePrime 0.038429937
  mass : SwitchedCost (5.81637/1.78107212) 0.195422655864
  two : Twofold
  ledger : Triple.ChenInput
  size : Triple.MassInput
  three : Triple.Three 3.246034
  price : StripPrice 3 4 3.246034




def allowance (a c ε : ℝ) (x y : ℕ) := c*forecast x - (a+ε)*forecast y





end
end PrimeWindows.Benchmark
