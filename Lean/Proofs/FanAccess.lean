module
public import FanUnique

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000


open Calculator.Cone
noncomputable section

def entry (rows : List (List ℤ)) (i k : ℕ) : ℝ :=
  ((rows[i]?.getD [])[k]?.getD 1 : ℤ)

theorem present {rows : List (List ℤ)}
    (p : ∀ r ∈ rows, ∀ x ∈ r, 0 ≤ x) (i : ℕ) :
    Wall (rows.map tight) (entry rows) i := by
  constructor
  · intro k
    unfold entry
    cases h : rows[i]? with
    | none => simp
    | some r =>
      simp only [Option.getD_some]
      have m := List.mem_of_getElem? h
      cases g : r[k]? with
      | none => simp
      | some x =>
        simp only [Option.getD_some]
        exact_mod_cast p r m x (List.mem_of_getElem? g)
  intro k
  simp only [entry,mask,List.getElem?_map]
  cases rows[i]? with
  | none => simp
  | some r => simp [tight_at]

theorem visible {m : List ℕ} {F : ℕ → Slack} {c : Cell} {s : Slack}
    (h : inCone m F c s) (hc : c ≠ []) (q : code m c = 0) (k : ℕ) :
    0 < s k := by
  apply lt_of_le_of_ne (pos h k)
  intro e
  have hn := (active h hc k).mpr e.symm
  simp [q] at hn

theorem weighted {m : List ℕ} {F : ℕ → Slack} {c : Cell} (wall : ∀ i, Wall m F i)
    (n : ℕ) (len : c.length = n) (a : V n) (p : ∀ i, 0 < a i) :
    inCone m F c (fun k => ∑ i : Fin n, a i * F (c[i.val]?.getD 0) k) := by
  induction n generalizing c with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    simp [inCone]
  | succ n ih =>
    cases c with
    | nil => simp at len
    | cons j v =>
      have h := ih (c:=v) (by simpa using len) (fun i => a i.succ) (fun i => p _)
      refine ⟨wall _,a 0,p _,_,h,?_⟩
      intro k
      simp [Fin.sum_univ_succ]

/-- The fan checker uses vertex serial numbers with zero-based indices. -/
def index (c : Cell) (i : Fin 6) := c[i.val]?.getD 0
def vertex (ps : List Point) (j : ℕ) : Point := ps[j]?.getD ⟨0,0,0,0,0⟩
def vertices (ps : List Point) (c : Cell) (i : Fin 6) := vertex ps (index c i)
def points (ps : List Point) (c : Cell) := c.map (vertex ps)
