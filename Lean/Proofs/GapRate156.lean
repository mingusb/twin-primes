module
public import GapRate

@[expose] public section


/-! Convert the number of good translates to distinct prime starts.
There are at most 34 choices for the location of the first prime. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Benchmark

theorem translate_data {n m x : ℕ} {H : Finset ℕ} {R : ℕ → Prop}
    (h : n ∈ translates H m x R) :
    n ∈ Ioc x (2*x) ∧ interval m x n ∧ R n ∧ 1 < (hits H n).card :=
  mem_filter.mp h






end
end PrimeWindows.Gap.Bare
