import GapKnots

/-! Nonnegative integer upper sums in units of 10^(-12). The
coordinate is measured in billionths. The exponential step uses a
separate scale of 10^15. -/
namespace PrimeWindows.Gap.Renewal
open Knots

def T : Nat := 1000000000
def K : Nat := 1000000000000
def Q : Nat := 1000000000000000
def Y : Nat := 286600000
def S : Nat := 10000000
def up (a b : Nat) := (a+b-1)/b

structure Cubic where
  c : Nat
  b : Nat
  a : Nat
  t : Nat

def poly (p : Line) : Cubic :=
  ⟨(2*(p.c0-p.c1+p.c2-p.c3)).natAbs,
   (6*p.c0-2*p.c1-6*p.c2+18*p.c3).natAbs,
   (6*p.c0+2*p.c1-6*p.c2-18*p.c3).natAbs,
   (2*(p.c0+p.c1+p.c2+p.c3)).natAbs⟩

def evalN (p : Cubic) (t : Nat) :=
  let x := p.c*S^3+t*(p.b*S^2+t*(p.a*S+t*p.t))
  23680632001327476*Y*(982*(10*Y+t)+180*(Y+164*t))*x

def evalD (t : Nat) := 2*10^33*(Y+164*t)*(10*Y+t)*(t+S)^3
def value (p : Cubic) (t : Nat) := up ((evalN p t)^2*K) ((evalD t)^2)

def decay (q : Nat) := up (q*960789439152326) Q
def cell (q : Nat) := up (q*39210560847679) Q

def series (p : Cubic) (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, q => q*900*K
  | n+1, j, q => cell q * value p (j*a/375) + series p a n (j+1) (decay q)

def atom (p : Cubic) (a : Nat) := up (a*series p a 300 0 Q) Q

def fromPoints (p : Cubic) : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: rest => value p a * (b-a) + fromPoints p b rest

def total (a b c : Nat) := up (a+b-418*c/1000) (15*T)

end PrimeWindows.Gap.Renewal
