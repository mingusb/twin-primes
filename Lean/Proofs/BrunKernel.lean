module
public import Std

@[expose] public section


/-! Untrusted table input, kernel-checked integer arithmetic. This
file depends only on Std. The mathematical interpretation of price
and block is proved in BrunConnect. -/
namespace PrimeWindows.checks

def radius (n : Nat) :=
  max (6000000000000*(n-2*6386907)/(2*94605261916)-1) (
  max (6000000000000*(n-2*12018139)/(2*90757122990)-1) (
  max (6000000000000*(n-2*23292529)/(2*86979313432)-1) (
  max (6000000000000*(n-2*44456649)/(2*83517415066)-1) (
  max (6000000000000*(n-2*79824171)/(2*80587606526)-1) (0)))))

def price (u v a b n : Nat) : Nat × Nat :=
  let z := radius n
  let t := if u ≤ a+z then a+z else max 1 (min u (b-z))
  let d := (a-1)*(b-1)
  let r := if d ≤ v^2 then a+z else b-z
  (2*10^30*n*(t^2+u^2)/t,
   (2*10^30*n*((a+b-1-r)*v^2+r*d)+(d-1))/d)

def block (u v w : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0,0)
  | a, n::ns =>
    let r := price u v a (a+w) n
    let s := block u v w (a+w) ns
    (r.1+s.1,r.2+s.2)

/-- The certificate stores a row count in each base-2^32 digit, in
increasing order, least significant digit first. -/
def counts : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, b => (b%4294967296) :: counts k (b/4294967296)

/-- Each run specifies a fixed width and all the actual block counts.
Joining runs keeps the data, including their original order. -/
inductive Book where
  | run (a w : Nat) (ns : List Nat)
  | join (left right : Book)

/-- The only constructor for raw data checks its arithmetic. The join
constructor also checks that two subintervals meet exactly. -/
inductive Checked (u v : Nat) : Book → Nat → Nat → Nat → Nat → Prop
  | run {a w l h : Nat} {ns : List Nat}
      (ok : block u v w a ns = (l,h)) (large : 402 ≤ a) :
      Checked u v (.run a w ns) a (a+w*ns.length) l h
  | join {s t : Book} {a b c x y z w : Nat}
      (left : Checked u v s a b x y) (right : Checked u v t b c z w) :
      Checked u v (.join s t) a c (x+z) (y+w)

end PrimeWindows.checks
