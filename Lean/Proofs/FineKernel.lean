module
public import RampKernel

@[expose] public section


/-! Separate arithmetic for the finer logarithm and subdivision.
This file still depends only on Std. -/
namespace PrimeWindows.checks

def tightTop (x y : Nat) :=
  2*((105*x*y^6+35*x^3*y^4+21*x^5*y^2+15*x^7)*(y^2-x^2)+105*x^9)
def tightBot (x y : Nat) := 105*y^7*(y^2-x^2)
def tightDen (p : Nat) := 3500000000 * tightBot (Y-p) (Y+p)
def tightNum (p : Nat) :=
  let x := Y-p
  let y := Y+p
  min (tightDen p) (3501167594 * tightBot x y - 10^10 * tightTop x y)

def tightCoupon (a b n : Nat) :=
  if a < 7*10^18 then 0 else
  let s := tightNum (a-1)
  let d := tightDen (a-1)
  2*10^30*n*s^2*(3*d-2*s)/(b*d^3)

def lots : Nat → Nat → Nat → List Nat → Nat
  | 0, a, w, ns => tightCoupon a (a+w*ns.length) ns.sum
  | i+1, a, w, ns =>
    let left := ns.take 32
    let b := a+w*left.length
    tightCoupon a b left.sum + lots i b w (ns.drop 32)

def reprice : Book → Nat
  | .run a w ns => if a < 69*10^17 then 0 else lots 31 a w ns
  | .join s t => reprice s + reprice t

end PrimeWindows.checks
