module
public import ConeChart
public import TwinBins

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

/-- The first three exponents are coordinates. The fourth is determined
by their sum. A homogeneous row can denote either a vertex or a plane. -/
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Repr

def add (p q : Row) : Row := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def mul (n : ℤ) (p : Row) : Row := ⟨n*p.a,n*p.b,n*p.c,n*p.d⟩
def neg (p : Row) := mul (-1) p
def one : Row := ⟨1,1,1,1⟩
def first : Row := ⟨1,0,0,0⟩
def second : Row := ⟨0,1,0,0⟩
def third : Row := ⟨0,0,1,0⟩
def last : Row := ⟨0,0,0,1⟩
def dot (p q : Row) : ℤ := p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d
def prod (p : Row) : ℤ := p.a*p.b*p.c*p.d
def rest (x : V 3) := 1-x 0-x 1-x 2
def eval (p : Row) (x : V 3) := p.a*x 0+p.b*x 1+p.c*x 2+p.d*rest x
def pt (L : ℤ) (p : Row) : V 3 := ![p.a/L,p.b/L,p.c/L]

def group : ℕ → Row
  | 0 => last
  | 1 => add first second
  | 2 => add first third
  | _ => add second third

def lo (i : ℕ) := add (mul 48 (group i)) (mul (-17) one)
def hi (i : ℕ) := add (mul 31 one) (mul (-80) (group i))

structure Tag where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

namespace Tag
def bound : ℕ → ℤ
  | 0 => 12313
  | 1 => 16300
  | 2 => 21100
  | 3 => 26400
  | 4 => 27500
  | _ => 100000

def mult (g : Tag) : ℕ :=
  let z (j : ℕ) := [g.a,g.b,g.c].count j
  PrimeWindows.TwinBins.repair (PrimeWindows.TwinBins.raw (z 0) (z 1) (z 2) (z 3))

def bin (p : Row) (i : ℕ) : List Row :=
  [add (mul 100000 p) (mul (-bound i) one),
    add (mul (bound (i+1)) one) (mul (-100000) p)]

def walls (g : Tag) : List Row :=
  [add second (neg first),add third (neg second),add last (neg third)] ++
  bin first g.a ++ bin second g.b ++ bin third g.c ++ bin last 4

def chamber (g : Tag) := {x : V 3 | ∀ p ∈ g.walls, 0 < eval p x}
end Tag

def det (a b c : Row) :=
  a.a*(b.b*c.c-b.c*c.b) - a.b*(b.a*c.c-b.c*c.a) + a.c*(b.a*c.b-b.b*c.a)

structure Tet where
  L : ℤ
  index : ℕ
  weights : Row
  cap : ℤ
  v0 : Row
  v1 : Row
  v2 : Row
  v3 : Row
  amount : ℕ

namespace Tet
variable (t : Tet)

def vertices := [t.v0,t.v1,t.v2,t.v3]
def corners : Fin 4 → Row := ![t.v0,t.v1,t.v2,t.v3]
def chart (i : Fin 4) := pt t.L (t.corners i)
def volume6 : ℤ :=
  |det (add t.v1 (neg t.v0)) (add t.v2 (neg t.v0)) (add t.v3 (neg t.v0))|
def score (v : Row) := min (dot (lo t.index) v) (dot (hi t.index) v)
def credit := t.score t.v0 + t.score t.v1 + t.score t.v2 + t.score t.v3
def side (p : Row) : Bool :=
  t.vertices.all (fun v => decide (0 ≤ dot p v)) &&
  t.vertices.any (fun v => decide (0 < dot p v))
def vertexOk (v : Row) : Bool :=
  decide (dot one v = t.L) && decide (0 ≤ t.score v) &&
  decide (dot t.weights v ≤ t.cap*t.L)
def ratio : Bool :=
  decide ((t.amount:ℤ)*24*2000*t.cap^4*t.L^4 ≤
    10^14 * t.volume6*t.credit*256*prod t.weights*131)
def check (g : Tag) : Bool :=
  decide (0 < t.L) && decide (0 < t.cap) && decide (0 < t.volume6) &&
  decide (0 < t.weights.a) && decide (0 < t.weights.b) &&
  decide (0 < t.weights.c) && decide (0 < t.weights.d) &&
  t.vertices.all t.vertexOk && g.walls.all t.side && t.ratio

end Tet

inductive Tree
  | leaf (t : Tet)
  | split (p : Row) (left right : Tree)

namespace Tree
def side (p : Row) : Tree → Bool
  | leaf t => t.side p
  | split _ l r => side p l && side p r

def check (g : Tag) : Tree → Bool
  | leaf t => t.check g
  | split p l r => check g l && check g r && side p l && side (neg p) r

def count : Tree → ℕ
  | leaf _ => 1
  | split _ l r => count l + count r

def amount : Tree → ℕ
  | leaf t => t.amount
  | split _ l r => amount l + amount r

def cells : Tree → Set (V 3)
  | leaf t => cell t.chart
  | split _ l r => cells l ∪ cells r
end Tree

end
end Calculator.GroupPrice
