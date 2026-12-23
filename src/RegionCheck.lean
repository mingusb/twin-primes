import Mathlib.Tactic.Ring

/-! Finite certificates for two positive integrals. Facets are numbered
from the least significant bit. For each cone the apex lies outside
the supporting face containing all other vertices. Two cones with a
common apex and different active sets have disjoint interiors. -/
namespace PrimeWindows.Regions

structure Point where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

def shift (q p : Point) : Point :=
  ⟨q.a-p.a,q.b-p.b,q.c-p.c,q.d-p.d,q.e-p.e⟩

def det3 (r s t : Point) : Nat :=
  let mbc := s.b*t.c - s.c*t.b
  let mac := s.a*t.c - s.c*t.a
  let mab := s.a*t.b - s.b*t.a
  let mabc := r.a*mbc - r.b*mac + r.c*mab
  mabc.natAbs

def det5 (r s t u v : Point) : Nat :=
  let mde := u.d*v.e - u.e*v.d
  let mce := u.c*v.e - u.e*v.c
  let mcd := u.c*v.d - u.d*v.c
  let mcde := t.c*mde - t.d*mce + t.e*mcd
  let mbe := u.b*v.e - u.e*v.b
  let mbd := u.b*v.d - u.d*v.b
  let mbde := t.b*mde - t.d*mbe + t.e*mbd
  let mbc := u.b*v.c - u.c*v.b
  let mbce := t.b*mce - t.c*mbe + t.e*mbc
  let mbcd := t.b*mcd - t.c*mbd + t.d*mbc
  let mbcde := s.b*mcde - s.c*mbde + s.d*mbce - s.e*mbcd
  let mae := u.a*v.e - u.e*v.a
  let mad := u.a*v.d - u.d*v.a
  let made := t.a*mde - t.d*mae + t.e*mad
  let mac := u.a*v.c - u.c*v.a
  let mace := t.a*mce - t.c*mae + t.e*mac
  let macd := t.a*mcd - t.c*mad + t.d*mac
  let macde := s.a*mcde - s.c*made + s.d*mace - s.e*macd
  let mab := u.a*v.b - u.b*v.a
  let mabe := t.a*mbe - t.b*mae + t.e*mab
  let mabd := t.a*mbd - t.b*mad + t.d*mab
  let mabde := s.a*mbde - s.b*made + s.d*mabe - s.e*mabd
  let mabc := t.a*mbc - t.b*mac + t.c*mab
  let mabce := s.a*mbce - s.b*mace + s.c*mabe - s.e*mabc
  let mabcd := s.a*mbcd - s.b*macd + s.c*mabd - s.d*mabc
  let mabcde := r.a*mbcde - r.b*macde + r.c*mabde - r.d*mabce + r.e*mabcd
  mabcde.natAbs

/-- Coordinates D, w, z. The fourth exponent is 1-w-z. -/
def triple (A C : Int) (middle : Bool) (L : Int) (p : Point) : List Int :=
  let base := [1000000*p.a-615255*L,5*L-8*p.a,
    2*L-5*p.a+3*p.b,L-p.a-p.b]
  base ++ if middle then [36*p.c-A*L,L-2*p.b-p.c]
    else [21*p.c-C*L,5*p.a-2*L-3*p.c]

/-- Ordered marks r, s, t, d followed by the smaller cofactor y.
The first two small primes are distinguished in the cofactor test. -/
def six (three : Bool) (L : Int) (p : Point) : List Int :=
  let S := p.a+p.b+p.c+p.d
  let z := L-S-p.e
  let base := [12*p.a-L,p.b-p.a,p.c-p.b,5*L-36*p.c,
    36*p.d-5*L,2*L-7*p.d,17*L-42*(p.c+p.d),
    8*(S+p.a)-5*L,7*z-2*L,L-3*z]
  base ++ if three then [36*p.e-5*L,p.d-p.e] else [p.e-p.b,p.c-p.e]

def tight : List Int → Nat
  | [] => 0
  | n :: ns => 2*tight ns + if n == 0 then 1 else 0

def common : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: cs => a &&& common (b :: cs)

def nested : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: cs =>
    let m := common (b :: cs)
    ((a &&& m) != m) && nested (b :: cs)

abbrev Cell := List Nat

/-- Check on adjacent paths. Within each common face the apex must
be the same. The subfaces have strictly ordered masks at the first
split. Identical paths are rejected. -/
def before (m : List Nat) : Cell → Cell → Bool
  | i :: is, j :: js =>
    let u := common (is.map fun t => m[t]?.getD 0)
    let v := common (js.map fun t => m[t]?.getD 0)
    i == j && (u < v || (u == v && before m is js))
  | _, _ => false

def ordered (m : List Nat) : List Cell → Bool
  | [] | [_] => true
  | a :: b :: cs => before m a b && ordered m (b :: cs)

def shape (L : Nat) (walls : Int → Point → List Int)
    (ps : List Point) (cs : List Cell) : Bool :=
  let rows := ps.map (walls L)
  let m := rows.map tight
  rows.all (fun r => r.all (fun t => t ≥ 0)) &&
    cs.all (fun c => c.all (· < ps.length) &&
      nested (c.map fun t => m[t]?.getD 0)) && ordered m cs

def scale : Nat := 10^14

/-- Floors of volume times density at the barycentre. The two
formulas include the coefficients 2 and 16/5 respectively. -/
def credit (L : Nat) (vs : List Point) : Nat :=
  let a := (vs.map (fun p => p.a.toNat)).sum
  let b := (vs.map (fun p => p.b.toNat)).sum
  let c := (vs.map (fun p => p.c.toNat)).sum
  match vs with
  | [p,q,r,s] =>
    let v := det3 (shift q p) (shift r p) (shift s p)
    scale*2*v*4^5*L^2 / (6*a*a*b*c*(4*L-b-c))
  | [p,q,r,s,t,u] =>
    let d := (vs.map (fun i => i.d.toNat)).sum
    let e := (vs.map (fun i => i.e.toNat)).sum
    let v := det5 (shift q p) (shift r p) (shift s p) (shift t p) (shift u p)
    scale*16*v*6^6*L / (5*120*a*b*c*d*e*(6*L-a-b-c-d-e))
  | _ => 0

def amount (L : Nat) (ps : List Point) (cs : List Cell) : Nat :=
  (cs.map fun c => credit L (c.map fun i => ps[i]?.getD ⟨0,0,0,0,0⟩)).sum

end PrimeWindows.Regions
