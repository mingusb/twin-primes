module
public import CancelForms
public import CutIntegral

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000

def slack (three : ℕ) (b L : ℕ) (x : V 5) : Slack :=
  fun j => ((walls three b L)[j]?.getD 1) x

theorem lin (three : ℕ) (b L k : ℕ) : flat (fun x => slack three b L x k) := by
  unfold slack
  cases h : (walls three b L)[k]? with
  | none => exact fixed 1
  | some f =>
    exact flat_forms (coordinate _) (coordinate _) (coordinate _) (coordinate _)
      (coordinate _) (fixed (L:ℝ)) three b _ (List.mem_of_getElem? h)

theorem apply_at (v : V 5) (three : ℕ) (b L : ℕ) :
    (walls three b L).map (fun f => f v) =
      forms three b (L:ℝ) (L*v 0) (L*v 1) (L*v 2) (L*v 3) (L*v 4) := by
  by_cases hc : three = 5 <;> by_cases hd : three = 3 <;> match b with
    | 0 | 1 | _+2 => simp [walls,forms,beq_iff_eq,hc,hd]

theorem cast_forms (L : ℕ) (three : ℕ) (b : ℕ) (p : Point) :
    (Cancel.support three b L p).map Int.cast =
      forms three b (L:ℝ) p.a p.b p.c p.d p.e := by
  by_cases hc : three = 5 <;> by_cases hd : three = 3 <;> match b with
    | 0 | 1 | _+2 => norm_num [Cancel.support,forms,beq_iff_eq,hc,hd]

theorem match_at {L : ℕ} (hL : 0 < L) (three : ℕ) (b k : ℕ) (p : Point) :
    slack three b L (xy L p) k = (((Cancel.support three b L p)[k]?.getD 1 : ℤ):ℝ) := by
  have l : (L:ℝ) ≠ 0 := by positivity
  have e := apply_at (xy L p) three b L
  simp [xy,mul_div_cancel₀ _ l] at e
  rw [← cast_forms L three b p] at e
  have h := congrArg (fun z : List ℝ => z[k]?) e
  simp only [List.getElem?_map] at h
  unfold slack
  cases h₁ : (walls three b L)[k]? <;> cases h₂ : (Cancel.support three b L p)[k]? <;>
    simp [h₁,h₂] at h ⊢
  exact h


def affineCut (t b : ℕ) {L : ℕ} (p : 0 < L) : Offset.Chart (Cancel.support t b) L :=
  ⟨slack t b L,lin t b L,fun k x => match_at p t b k x⟩
