module
public import CancelReal

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000

def lot (three : ℕ) (b : ℕ) : Set (V 5) := {v |
  ∀ y ∈ forms three b (1:ℝ) (v 0) (v 1) (v 2) (v 3) (v 4), 0 < y}

theorem scaled_forms (three : ℕ) (b : ℕ) (l r s t d y : ℝ) :
    forms three b l (l*r) (l*s) (l*t) (l*d) (l*y) =
    (forms three b (1:ℝ) r s t d y).map (l*·) := by
  by_cases h : three = 5 <;> by_cases g : three = 3 <;> match b with
    | 0 | 1 | _+2 =>
      simp [forms,beq_iff_eq,h,g]
      ring_nf
      simp

theorem inlot {three : ℕ} {b L : ℕ} {v : V 5} (h : 0 < L) (p : ∀ k, 0 < slack three b L v k) :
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

theorem open_lot (three : ℕ) (b : ℕ) : IsOpen (lot three b) := by
  have hx : lot three b = {v | ∀ f ∈ walls three b 1, 0 < f v} := by
    ext v
    have x := apply_at v three b 1
    simp only [Nat.cast_one,one_mul] at x
    simp only [lot,mem_ofPred_eq, ← x, List.forall_mem_map]
  rw [hx]
  apply open_pos
  have n (m : ℕ) [Nat.AtLeastTwo m] : Continuous (ofNat(m) : WallForm) :=
    continuous_const (y := (ofNat(m):ℝ))
  by_cases h : (three == 5) = true <;> by_cases g : (three == 3) = true <;> match b with
    | 0 | 1 | _+2 =>
      simp only [walls,forms,List.forall_mem_append,h,g,Bool.false_eq_true,ite_false,ite_true,
        List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      repeat' first | apply And.intro | apply Continuous.sub | apply Continuous.add |
        apply Continuous.mul | apply n | apply continuous_const | apply continuous_apply
