module
public import PairJoint
public import GapNetwork

@[expose] public section


/-! Compare each input separately, then recompute the consequences of
the winning combination. All asymptotic estimates use one normalization.
A statement about a fixed cutoff still requires evidence at that cutoff. -/
namespace PrimeWindows.Benchmark
open Filter ShiftTest
noncomputable section

structure Policy where
  a : ℝ
  b : ℝ
  c : ℝ
  k : ℝ
  ceiling : CountLimit a
  full : LargePool b
  part : SmallPool c
  strip : StripPrice 3 4 k

namespace Policy

def combine (p q : Policy) : Policy where
  a := min p.a q.a
  b := max p.b q.b
  c := max p.c q.c
  k := min p.k q.k
  ceiling := by
    rcases le_total p.a q.a with h|h
    · exact (min_eq_left h).symm ▸ p.ceiling
    · exact (min_eq_right h).symm ▸ q.ceiling
  full := by
    rcases le_total p.b q.b with h|h
    · rw [max_eq_right h]; exact q.full
    · rw [max_eq_left h]; exact p.full
  part := by
    rcases le_total p.c q.c with h|h
    · rw [max_eq_right h]; exact q.part
    · rw [max_eq_left h]; exact p.part
  strip := strip_wins p.strip q.strip

def addAll (p : Policy) (ps : List Policy) := ps.foldl combine p

def Better (q p : Policy) : Prop :=
  q.a ≤ p.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧ q.k ≤ p.k

theorem improves (p : Policy) (ps : List Policy) : (p.addAll ps).Better p := by
  induction ps generalizing p with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | cons q qs ih =>
    obtain ⟨a,b,c,d⟩ := ih (p.combine q)
    exact ⟨a.trans (min_le_left _ _),(le_max_left _ _).trans b,
      (le_max_left _ _).trans c,d.trans (min_le_left _ _)⟩

/-- Keep the stronger of a direct lower bound and the full population
minus the cost of removing products outside the specified ratio. -/
def candidates (p : Policy) (δ : ℝ) := max p.c (p.b-p.k*Real.log (4/3)-δ)

theorem usable (p : Policy) {δ : ℝ} (d : 0 < δ) : SmallPool (p.candidates δ) := by
  unfold candidates
  rcases le_total p.c (p.b-p.k*Real.log (4/3)-δ) with h|h
  · rw [max_eq_right h]
    exact PairBand.pool_bound p.full p.strip (sub_lt_self _ d)
  · rw [max_eq_left h]
    exact p.part

theorem more {p q : Policy} (h : q.Better p) (δ : ℝ) :
    p.candidates δ ≤ q.candidates δ :=
  max_le_max h.2.2.1 (sub_le_sub (sub_le_sub h.2.1
    (mul_le_mul_of_nonneg_right h.2.2.2 (Real.log_nonneg (by norm_num)))) le_rfl)

def room (p : Policy) (δ ε : ℝ) (x : ℕ) (l r : ℝ) :=
  credit p.a p.b (p.candidates δ) ε x l r

theorem room_grows (p : Policy) (old extra : List Policy) (δ ε : ℝ) (x : ℕ)
    {l r l' r' : ℝ} (hl : l' ≤ l) (hr : r' ≤ r) :
    (p.addAll old).room δ ε x l r ≤ (p.addAll (old++extra)).room δ ε x l' r' := by
  have h : (p.addAll (old++extra)).Better (p.addAll old) := by
    unfold addAll
    rw [List.foldl_append]
    exact improves _ _
  exact credit_improves (forecast_ge _) (forecast_ge _) h.1 h.2.1 (more h δ) hl hr

def Ready (p : Policy) (δ ε : ℝ) (x : ℕ) :=
  ∀ l r : ℝ, allProducts (2*x) ≤ l → splitProducts (2*x) ≤ r →
    p.room δ ε x l r ≤ (T x:ℝ)

theorem ready (p : Policy) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∀ᶠ x in atTop, p.Ready δ ε x :=
  receive p.ceiling p.full (p.usable d) e

def addWindow {p : Policy} {δ ε : ℝ} {x : ℕ} (h : p.Ready δ ε x)
    (l : Bounds (allProducts (2*x))) (r : Bounds (splitProducts (2*x)))
    (w : Window x) : Window x :=
  w.merge ⟨p.room δ ε x l.hi r.hi,w.hi,h _ _ l.upper r.upper,w.upper⟩

theorem addWindow_refines {p : Policy} {δ ε : ℝ} {x : ℕ} (h : p.Ready δ ε x)
    (l : Bounds (allProducts (2*x))) (r : Bounds (splitProducts (2*x)))
    (w : Window x) : (addWindow h l r w).Refines w :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem conclude (p : Policy) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε)
    (needed : RejectBudget p.a (p.candidates δ) ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve p.ceiling (p.usable d) e needed

#print axioms room_grows
#print axioms ready
#print axioms conclude
end Policy
end
end PrimeWindows.Benchmark
