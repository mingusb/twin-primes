module
public import GapSplit154
public import GapTraceCost

@[expose] public section


/-! Interface to replace one or both rows of bounds. Both linear
contributions and the three quadratic ones are charged. -/
namespace PrimeWindows.Gap.Split
open Finset Classical
noncomputable section

open Projection
def linear (a : Row) := 2*(expense a.v a.p + expense a.u a.q)

def penalty (a : Row) : ℝ :=
  0.15952747*a.v+1.23965617*a.u+2.463935*a.f

def debit (a : Row) : ℝ :=
  47.71119679817067*a.v + 63.47128479430591*a.u + 47.78367129657263*a.f

def num (a b : Row) : ℝ := 0.95551662473790042 -
    (linear a+linear b+penalty a+penalty b)/10^6 -
    (0.000000417*0.266 + 45*0.0000000646 + 0.00012564/44)
def den (a b : Row) : ℝ := 0.955004324912873 + 0.000001919495508154 +
    (debit a+debit b)/10^6

structure Bounds {P W : ℝ} (m : LossData P W) (l g : Row) : Prop
    extends Parts m l g where
  V : 10^6*m.full.h.v ≤ l.v + g.v
  U : 10^6*m.full.h.u ≤ l.u + g.u
  F : 10^6*m.full.h.f ≤ l.f + g.f

theorem range_of {P W : ℝ} {m : LossData P W} {a b : Row}
    (h : Bounds m a b) : num a b ≤ P ∧ W ≤ den a b := by
  have s := m.nonneg
  have e := Projection.envelope s.1 s.2.1 s.2.2
  have t : m.first + m.second + m.third ≤ loss m.full.h.v m.full.h.u m.full.h.f :=
    add_le_add (add_le_add m.projection m.inner) m.outer
  have c := ordinary_price m.total m.control.1 m.control.2.1 m.control.2.2
  constructor
  · unfold num linear penalty
    linarith only [m.prime,h.linearV,h.linearU,t.trans e,h.V,h.U,h.F]
  · unfold den debit
    linarith only [c,m.price,h.V,h.U,h.F,full_price m.full.vc m.full.mc m.full.uc]

theorem implies_margin {P W : ℝ} {m : LossData P W} {a b : Row}
    (h : Bounds m a b) {r : ℝ} (nr : 0 ≤ r) (ok : (1+r)*den a b < num a b) :
    (1+r)*W < P :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (range_of h).2 (by positivity))
    (ok.trans_le (range_of h).1)

theorem implies_force {P W : ℝ} {m : LossData P W} {a b : Row}
    (h : Bounds m a b) {H : Finset ℕ} {s : Bare.Trial H} {c : ℝ}
    (link : Bare.Price.Linked s Bare.Price.changed)
    (above : P - Bare.ε ≤ s.prime) (below : s.total ≤ W + Bare.ε)
    (ok : 1.013393385*c + 2*Bare.ε < num a b - den a b) :
    Bare.Price.Forces s c := by
  intro two
  have d := Bare.Price.budget link Bare.Price.revised two
  obtain ⟨f,g⟩ := range_of h
  linarith only [d,f,g,above,below,ok]

theorem price_gap {C : ℝ} (h : 0.00550296253 < C) : 457.85*cost < C := by
  unfold cost
  linarith only [h]

#print axioms range_of
#print axioms implies_margin
#print axioms implies_force
#print axioms price_gap

end
end PrimeWindows.Gap.Split
