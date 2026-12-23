import Std

/-! Integer lower sums for the two sieve integrals in (4.14) and (5.4)
of Ratliff, doi:10.5281/zenodo.24441524. Independent uniform mesh.
The numerical theorem concerns these finite sums only. See chen.md. -/
namespace Calculator.ChenGrid

def unit : Nat := 16777216
def scale : Nat := 1152921504606846976

def gain (n i j k : Nat) (initial : Bool) : Nat :=
  if initial then
    let b := 32*n/7
    let w := i+j
    let z := w+k
    max (min (4*(n+w)) (8*n-12*(w+2))) (min (4*(n+z)) (8*n-12*(z+3))) - b
  else
    let t := i+1
    let u := j+1
    let v := k+1
    let p := 4*n-16*t
    let a := min (4*j) (p-12*u)
    let b := min (4*(j+k)) (p-12*(u+v))
    let c := min (n-4*t-3*v) (4*(n-t-4*u))
    let d := if t+4*u+v < n && 5*t+4*u+5*v < 2*n then min (4*k) (p-12*v) else 0
    let e := if 4*t+u+v < n && 4*t+5*u+5*v < 2*n then
               min (4*(j+k-t)) (4*(n-t-3*u-3*v)) else 0
    max (max a b) (max c (max d e))

def reduction (s h : Nat) : Nat :=
  let stop := s+h
  let r := min stop (3*unit)
  let a := 2*unit*scale*(r-s) / (r*s)
  let b := (min stop (13*unit/4) - max s (3*unit)) * (scale/(8*unit))
  let c := (min stop (7*unit/2) - max s (13*unit/4)) * (scale/(16*unit))
  a+b+c

def cell (n i j k : Nat) (initial : Bool) : Nat :=
  let e := (if initial then 32*n/7-8*i else 4*(n-i))-8*(j+k)
  let s := (e*unit + 8*k-1)/(8*k)
  let h := gain n i j k initial * unit / (8*(k+1))
  reduction s h * n / ((i+1)*(j+1)*(k+1)*(k+1))

def subtotal (lo : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => subtotal lo f n + f (lo+n)

def row (n i j : Nat) (initial : Bool) : Nat :=
  let d := if initial then 32*n/7-8*i else 4*(n-i)
  let k := (d-8*j)/36+1
  subtotal k (fun l => cell n i j l initial) (j-k)

def slab (n i : Nat) (initial : Bool) : Nat :=
  let hi := if initial then i else (n-i-1)/6
  let d := if initial then 32*n/7-8*i else 4*(n-i)
  let j := (d+36)/44+1
  subtotal j (fun r => row n i r initial) (hi-j)

def initialSum (n : Nat) := subtotal 1 (fun i => slab n i true) (n/7-1)

def quotientSum (n : Nat) := subtotal (n/7) (fun i => slab n i false) (n/4-n/7)

-- The following two reductions use the Lean kernel. No native compiler
-- oracle or imported numerical certificate enters these equalities.
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 8192 in
theorem initial_exact : initialSum 896 = 29046954338414832 := by decide +kernel

set_option maxHeartbeats 450000000 in
set_option maxRecDepth 8192 in
theorem quotient_exact : quotientSum 896 = 66944313157426310 := by decide +kernel

theorem total : initialSum 896 + quotientSum 896 = 95991267495841142 := by
  rw [initial_exact, quotient_exact]

#print axioms initial_exact
#print axioms quotient_exact
#print axioms total
end Calculator.ChenGrid
