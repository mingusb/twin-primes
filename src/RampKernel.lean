import BrunKernel

/-! Price of the part of the finite sum already covered by a smooth
tail estimate. Packets use the very same counts as the unsmoothed sum. -/
namespace PrimeWindows.checks

def Y : Nat := 10^19

def top (x y : Nat) := 2*((3*x*y^2+x^3)*(y^2-x^2)+3*x^5)
def bot (x y : Nat) := 3*y^3*(y^2-x^2)
def denom (p : Nat) := 3500000000 * bot (Y-p) (Y+p)
def numer (p : Nat) :=
  let x := Y-p
  let y := Y+p
  min (denom p) (3501167594 * bot x y - 10^10 * top x y)

/-- A lower bound on the smooth share already paid for by this
packet, in units of the main 10^30 scale. -/
def coupon (a b n : Nat) :=
  if a < 7*10^18 then 0 else
  let s := numer (a-1)
  let d := denom (a-1)
  2*10^30*n*s^2*(3*d-2*s)/(b*d^3)

def credit : Book → Nat
  | .run a w ns => coupon a (a+w*ns.length) ns.sum
  | .join s t => credit s + credit t

end PrimeWindows.checks
