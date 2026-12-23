module
public import FanLinear

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


def slack (three : Bool) (b L : ℕ) (x : V 5) : Slack :=
  fun j => ((walls three b L)[j]?.getD 1) x

theorem lin (three : Bool) (b L k : ℕ) : flat (fun x => slack three b L x k) := by
  unfold slack
  cases h : (walls three b L)[k]? with
  | none => exact fixed 1
  | some f =>
    exact flat_forms (coordinate _) (coordinate _) (coordinate _) (coordinate _)
      (coordinate _) (fixed (L:ℝ)) three b _ (List.mem_of_getElem? h)

def xy (L : ℕ) (p : Point) : V 5 :=
  ![p.a/(L:ℝ),p.b/(L:ℝ),p.c/(L:ℝ),p.d/(L:ℝ),p.e/(L:ℝ)]

theorem apply_at (v : V 5) (three : Bool) (b L : ℕ) :
    (walls three b L).map (fun f => f v) =
      forms three b (L:ℝ) (L*v 0) (L*v 1) (L*v 2) (L*v 3) (L*v 4) := by
  cases three <;> match b with
    | 0 | 1 | _+2 => simp [walls,forms]

theorem cast_forms (L : ℕ) (three : Bool) (b : ℕ) (p : Point) :
    (Switch.support three b L p).map Int.cast =
      forms three b (L:ℝ) p.a p.b p.c p.d p.e := by
  cases three <;> match b with
    | 0 | 1 | _+2 => norm_num [Switch.support,forms]

theorem match_at {L : ℕ} (hL : 0 < L) (three : Bool) (b k : ℕ) (p : Point) :
    slack three b L (xy L p) k = (((Switch.support three b L p)[k]?.getD 1 : ℤ):ℝ) := by
  have l : (L:ℝ) ≠ 0 := by positivity
  have e := apply_at (xy L p) three b L
  simp [xy,mul_div_cancel₀ _ l] at e
  rw [← cast_forms L three b p] at e
  have h := congrArg (fun z : List ℝ => z[k]?) e
  simp only [List.getElem?_map] at h
  unfold slack
  cases h₁ : (walls three b L)[k]? <;> cases h₂ : (Switch.support three b L p)[k]? <;>
    simp [h₁,h₂] at h ⊢
  exact h

def records (three : Bool) (b L : ℕ) (ps : List Point) :=
  ps.map (Switch.support three b (L:ℤ))

def system (L : ℕ) (ps : List Point) (c : Cell) : Fin 6 → V 5 :=
  fun i => xy L (vertices ps c i)

theorem record {L : ℕ} (hL : 0 < L) {ps : List Point} {j : ℕ} (hj : j < ps.length)
    (three : Bool) (b k : ℕ) :
    entry (records three b L ps) j k = slack three b L (xy L (vertex ps j)) k := by
  unfold records entry vertex
  rw [match_at hL,List.getElem?_map,List.getElem?_eq_getElem hj]
  rfl
