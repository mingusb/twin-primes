module
public import BrunKernel

@[expose] public section


/-! A lower price that uses only the cumulative counts.
The right endpoint of a block is a denominator for both members. -/
namespace PrimeWindows.checks

def lowerRows (w : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | a, n::ns => 2*10^30*n/(a+w) + lowerRows w (a+w) ns

def rightPrice : Book → Nat
  | .run a w ns => lowerRows w a ns
  | .join s t => rightPrice s + rightPrice t

end PrimeWindows.checks
