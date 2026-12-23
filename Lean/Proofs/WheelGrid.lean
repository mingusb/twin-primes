module
public import WheelLines

@[expose] public section


/-! Select a useful estimate at each scale. The scale chooses which proof
to use. All resulting lines are valid at every length, so neither the
grid nor the choices made by the search are assumptions. -/
namespace PrimeWindows.Brun
open Finset

structure Cell where
  upper : Line
  lower : Line
deriving Repr, DecidableEq

def Sound (ps : List ℕ) (c : Cell) :=
  High ps c.upper ∧ Low ps c.lower

def evolve (k p : ℕ) (c t : Cell) : Cell :=
  let up := highNext c.upper t.lower p
  let low := lowNext c.lower t.upper p
  ⟨if (t.lower.rate/p)*2^k > D*t.lower.cost then up else c.upper,
   if low.rate*2^k > D*low.cost then low else ⟨0,0⟩⟩

theorem sound_evolve {ps : List ℕ} {p : ℕ} (f : Fresh ps p)
    {c t : Cell} (s : Sound ps c) (e : Sound ps t) (k : ℕ) :
    Sound (p::ps) (evolve k p c t) := by
  unfold Sound
  simp only [evolve]
  constructor
  · split
    · exact improve_high f s.1 e.2
    · exact trim f s.1
  · split
    · exact improve_low f s.2 e.1
    · exact zero _

def baseCell : Cell := ⟨⟨D,1⟩,⟨D,1⟩⟩
def get (s : List Cell) (i : ℕ) := s[i]?.getD (s.headD baseCell)

def advance (N p j : ℕ) (s : List Cell) :=
  (List.range (N+1)).map fun k => evolve k p (get s k) (get s (k-j))

def Valid (ps : List ℕ) (s : List Cell) := s ≠ [] ∧ ∀ c ∈ s, Sound ps c

theorem atIndex {ps : List ℕ} {s : List Cell} (h : Valid ps s) (i : ℕ) :
    Sound ps (get s i) := by
  apply h.2
  have ne := h.1
  unfold get
  cases eq : s[i]? with
  | some x => exact List.mem_of_getElem? eq
  | none =>
    cases s with
    | nil => exact absurd rfl ne
    | cons a s => exact List.mem_cons_self

theorem step_grid {ps : List ℕ} {p : ℕ} (f : Fresh ps p)
    {s : List Cell} (h : Valid ps s) (N j : ℕ) :
    Valid (p::ps) (advance N p j s) := by
  constructor
  · simp [advance]
  intro c hc
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
  exact sound_evolve f (atIndex h _) (atIndex h _) _

def grid (N : ℕ) : List (ℕ × ℕ) → List Cell
  | [] => [baseCell]
  | (p,j)::ps => advance N p j (grid N ps)

def mods (ps : List (ℕ × ℕ)) := ps.map Prod.fst

def free : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::ps => (decide (2 < p) && (mods ps).all (fun q => decide (p.Coprime q))) && free ps

theorem verified {ps : List (ℕ × ℕ)} (h : free ps = true) (N : ℕ) :
    Valid (mods ps) (grid N ps) := by
  induction ps with
  | nil =>
    refine ⟨by simp [grid],?_⟩
    intro c hc
    simp only [grid,List.mem_singleton] at hc
    exact hc.symm ▸ (show Sound [] baseCell from initial)
  | cons w ps ih =>
    obtain ⟨p,j⟩ := w
    simp only [free,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact step_grid (show Fresh (mods ps) p from h.1) (ih h.2) _ j

#print axioms verified

end PrimeWindows.Brun
