module
public import MatchedCounts
public import CombinedBudget

@[expose] public section


/-! A common currency for certified estimates. An enclosure carries its
actual real quantity as a type index. Two different populations or cutoffs
can be combined only after proving the relation between them. -/

namespace PrimeWindows.Benchmark
open ShiftTest SieveKit Filter
noncomputable section

structure Bounds (quantity : ℝ) where
  lo : ℝ
  hi : ℝ
  lower : lo ≤ quantity
  upper : quantity ≤ hi

namespace Bounds
variable {a b c : ℝ}

def merge (p q : Bounds a) : Bounds a :=
  ⟨max p.lo q.lo, min p.hi q.hi, max_le p.lower q.lower, le_min p.upper q.upper⟩

def includeAll (p : Bounds a) (ps : List (Bounds a)) := ps.foldl merge p

def Refines (q p : Bounds a) : Prop := p.lo ≤ q.lo ∧ q.hi ≤ p.hi

theorem tighter (p : Bounds a) (ps : List (Bounds a)) :
    (p.includeAll ps).Refines p := by
  induction ps generalizing p with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons q qs ih =>
    have h := ih (p.merge q)
    exact ⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩

theorem accumulates (p : Bounds a) (ps qs : List (Bounds a)) :
    (p.includeAll (ps++qs)).Refines (p.includeAll ps) := by
  unfold includeAll
  rw [List.foldl_append]
  exact tighter _ _

/-- Two directions of an exact additive identity. -/
def sum (p : Bounds a) (q : Bounds b) (h : c = a+b) : Bounds c :=
  ⟨p.lo+q.lo,p.hi+q.hi, by rw [h]; exact add_le_add p.lower q.lower,
    by rw [h]; exact add_le_add p.upper q.upper⟩

def difference (p : Bounds c) (q : Bounds a) (h : c = a+b) : Bounds b :=
  ⟨p.lo-q.hi,p.hi-q.lo,by linarith only [p.lower,q.upper,h],
    by linarith only [p.upper,q.lower,h]⟩

def exactValue (a : ℝ) : Bounds a := ⟨a,a,le_rfl,le_rfl⟩

def relabel (p : Bounds a) (h : a = b) : Bounds b :=
  ⟨p.lo,p.hi,p.lower.trans_eq h,h.symm.le.trans p.upper⟩

def nonnegative (p : Bounds a) (h : 0 ≤ a) : Bounds a :=
  ⟨max 0 p.lo,p.hi,max_le h p.lower,p.upper⟩

/-- Feed bounds on any two of the three quantities to the third. -/
def balance (p : Bounds a) (q : Bounds b) (r : Bounds c) (h : c = a+b) :
    Bounds a × Bounds b × Bounds c :=
  (p.merge (r.difference q (h.trans (add_comm _ _))),
   q.merge (r.difference p h),r.merge (p.sum q h))

theorem balanced (p : Bounds a) (q : Bounds b) (r : Bounds c) (h : c = a+b) :
    (p.balance q r h).1.Refines p ∧ (p.balance q r h).2.1.Refines q ∧
    (p.balance q r h).2.2.Refines r :=
  ⟨⟨le_max_left _ _,min_le_left _ _⟩,⟨le_max_left _ _,min_le_left _ _⟩,
    ⟨le_max_left _ _,min_le_left _ _⟩⟩

theorem propagate {p p' : Bounds c} {q q' : Bounds a} (h : c = a+b)
    (hp : p'.Refines p) (hq : q'.Refines q) :
    (p'.difference q' h).Refines (p.difference q h) :=
  ⟨sub_le_sub hp.1 hq.2,sub_le_sub hp.2 hq.1⟩
end Bounds

abbrev Window (x : ℕ) := Bounds (T x : ℝ)

def fromCounts {x : ℕ} (l : Bounds (primeCount x)) (h : Bounds (primeCount (2*x))) :
    Window x := (h.difference l (window x)).nonnegative (by positivity)

/-- Reuse a bound for this window to constrain both cumulative counts. -/
def reconcile {x : ℕ} (lo : Bounds (primeCount x)) (w : Window x)
    (hi : Bounds (primeCount (2*x))) :=
  lo.balance w hi (window x)

def existing {x : ℕ} (p : SieveKit.Floor x) (u : Window x) : Window x :=
  u.merge ⟨p.value,u.hi,Nat.cast_le.mpr p.valid,u.upper⟩

/-- Convert a real lower estimate back into the executable sieve interface.
Rounding upwards preserves even a small positive real gain. -/
def floorOf {x : ℕ} (p : Window x) : SieveKit.Floor x :=
  ⟨⌈p.lo⌉₊,Nat.ceil_le.mpr p.lower⟩

theorem closeWindows
    (supply : ∀ k : ℕ, ∃ x : ℕ, k < x ∧ ∃ w : Window x, 0 < w.lo) :
    PaperLib.Nat.TwinPrimeConjecture := by
  rw [TwinSpecification.unbounded]
  intro k
  obtain ⟨x,kx,w,h⟩ := supply k
  have pos : 0 < T x := by exact_mod_cast h.trans_le w.lower
  obtain ⟨p,xp,_,a,b⟩ := (count_pos x).mp pos
  exact ⟨p,kx.trans xp,a,b⟩

#print axioms Bounds.accumulates
#print axioms Bounds.balanced
#print axioms closeWindows
end
end PrimeWindows.Benchmark
