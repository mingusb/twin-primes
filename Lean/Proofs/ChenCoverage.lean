module
public import ChenTiles

@[expose] public section


/-! Coverage of the actual ordered region and the cost of all five
triangles. Common edges may be counted twice for an upper bound. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def region : Set Plane := {v | 3/11 ≤ v 0 ∧ v 0 ≤ v 1 ∧ v 1 ≤ z v}


theorem enters (T : Tri) (v : Plane) (s t : ℝ) (a : 0 ≤ s) (b : 0 ≤ t)
    (c : s+t ≤ 1)
    (hx : blend T.1.1 T.2.1.1 T.2.2.1 ![s,t] = v 0)
    (hy : blend T.1.2 T.2.1.2 T.2.2.2 ![s,t] = v 1) : v ∈ piece T := by
  refine ⟨![s,t],⟨a,b,c⟩,?_⟩
  rw [coordinates,hx,hy]
  ext i
  fin_cases i <;> rfl

set_option maxHeartbeats 700000 in
theorem cover {v : Plane} (h : v ∈ region) :
    ∃ T ∈ tiles (3/11), v ∈ piece T := by
  obtain ⟨p,q,r⟩ := h
  unfold z at r
  simp only [tiles,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  rcases le_total ((5:ℝ)/8) (v 0+v 1) with l|l
  · rcases le_total 5 (9*v 0+7*v 1) with k|k
    · left
      apply enters _ _ (11*(v 1-v 0)) (16*(1-v 0-2*v 1))
        (by linarith) (by linarith) (by linarith) <;> norm_num [blend] <;> ring
    · right; left
      apply enters _ _ ((176*v 0-48)/7) (88*(v 0+v 1)-55)
        (by linarith) (by linarith) (by linarith) <;> norm_num [blend] <;> ring
  · right; right
    rcases le_total 5 (2*v 0+14*v 1) with k|k
    · left
      apply enters _ _ ((88*v 0+616*v 1-220)/21) ((55-88*(v 0+v 1))/3)
        (by linarith) (by linarith) (by linarith) <;> norm_num [blend] <;> ring
    · right
      rcases le_total 2 (5*v 0+2*v 1) with m|m
      · left
        apply enters _ _ ((35-14*v 0-98*v 1)/3) (22*(v 1-v 0))
          (by linarith) (by linarith) (by linarith) <;> norm_num [blend] <;> ring
      · right
        apply enters _ _ (77*v 0-21) (22*(v 1-v 0))
          (by linarith) (by linarith) (by linarith) <;> norm_num [blend] <;> ring









#print axioms cover

end
end Calculator.ChenBridge.Triangle
