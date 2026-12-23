module
public import FanEstimate

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open MeasureTheory Set
def lot (three : Bool) (b : ℕ) : Set (V 5) := {v |
  ∀ y ∈ forms three b (1:ℝ) (v 0) (v 1) (v 2) (v 3) (v 4), 0 < y}

theorem scaled_forms (three : Bool) (b : ℕ) (l r s t d y : ℝ) :
    forms three b l (l*r) (l*s) (l*t) (l*d) (l*y) =
    (forms three b (1:ℝ) r s t d y).map (l*·) := by
  cases three <;> match b with
    | 0 | 1 | _+2 =>
      simp [forms]
      ring_nf
      simp

theorem inlot {three : Bool} {b L : ℕ} {v : V 5} (h : 0 < L) (p : v ∈ interior three b L) :
    v ∈ lot three b := by
  have m : ∀ y ∈ (walls three b L).map (fun f => f v), 0 < y := by
    intro y hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
    have hj' := p j
    simpa only [slack,hj,Option.getD_some] using hj'
  rw [apply_at,scaled_forms] at m
  intro y hy
  exact pos_of_mul_pos_right (m _ (List.mem_map_of_mem hy)) (by positivity)

theorem open_pos (l : List WallForm) (H : ∀ f ∈ l, Continuous f) :
    IsOpen {v | ∀ f ∈ l, 0 < f v} := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.forall_mem_cons] at H ⊢
    exact (isOpen_lt (continuous_const (y:=(0:ℝ))) H.1).inter (ih H.2)

theorem open_lot (three : Bool) (b : ℕ) : IsOpen (lot three b) := by
  have hx : lot three b = {v | ∀ f ∈ walls three b 1, 0 < f v} := by
    ext v
    have x := apply_at v three b 1
    simp only [Nat.cast_one,one_mul] at x
    simp only [lot,mem_ofPred_eq, ← x, List.forall_mem_map]
  rw [hx]
  apply open_pos
  have n (m : ℕ) [Nat.AtLeastTwo m] : Continuous (ofNat(m) : WallForm) :=
    continuous_const (y := (ofNat(m):ℝ))
  cases three <;> match b with
    | 0 | 1 | _+2 =>
      simp only [walls,forms,List.forall_mem_append,Bool.false_eq_true,ite_false,ite_true,
        List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      repeat' first | apply And.intro | apply Continuous.sub | apply Continuous.add |
        apply Continuous.mul | apply n | apply continuous_const | apply continuous_apply
