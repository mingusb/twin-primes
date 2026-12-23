import ChenCoverage

/-! Repeated subdivision covers the original ordered region. Each certificate
checks the same distinguished prime over a whole small triangle. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def refineTiles : ℕ → List Tri
  | 0 => tiles (3/11)
  | k+1 => (refineTiles k).flatMap quarter

set_option maxHeartbeats 1200000 in
theorem quarterCover {T : Tri} {x : Plane} (h : x ∈ piece T) :
    ∃ U ∈ quarter T, x ∈ piece U := by
  rcases T with ⟨a,b,c⟩
  obtain ⟨v,⟨s,t,e⟩,rfl⟩ := h
  simp only [quarter,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  by_cases ll : v 0 + v 1 ≤ 1/2
  · left
    apply enters _ _ (2*v 0) (2*v 1) (by linarith) (by linarith) (by linarith)
    all_goals simp [coordinates,blend,mid]; ring
  right
  by_cases lr : 1/2 ≤ v 0
  · left
    apply enters _ _ (2*v 0-1) (2*v 1) (by linarith) (by linarith) (by linarith)
    all_goals simp [coordinates,blend,mid]; ring
  right
  by_cases ul : 1/2 ≤ v 1
  · left
    apply enters _ _ (2*v 0) (2*v 1-1) (by linarith) (by linarith) (by linarith)
    all_goals simp [coordinates,blend,mid]; ring
  right
  apply enters _ _ (2*(v 0+v 1)-1) (1-2*v 0) (by linarith) (by linarith) (by linarith)
  all_goals simp [coordinates,blend,mid]; ring

theorem childCover (k : ℕ) {x : Plane} (h : x ∈ region) :
    ∃ T ∈ refineTiles k, x ∈ piece T := by
  induction k with
  | zero => exact cover h
  | succ k ih =>
    obtain ⟨T,t,e⟩ := ih
    obtain ⟨U,u,f⟩ := quarterCover e
    exact ⟨U,List.mem_flatMap.mpr ⟨T,t,u⟩,f⟩

def admissible (T : Tri) := decide (checked T true ∨ checked T false)

theorem certificates {k : ℕ} (a : (refineTiles k).all admissible = true)
    {T : Tri} (h : T ∈ refineTiles k) : ∃ b, checked T b := by
  have b := List.all_eq_true.mp a T h
  rcases of_decide_eq_true b with t|f
  · exact ⟨true,t⟩
  · exact ⟨false,f⟩

#print axioms childCover

end
end Calculator.ChenBridge.Triangle
