import ChenTiles

/-! Coverage of the actual ordered region and the cost of all five
triangles. Common edges may be counted twice for an upper bound. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def region : Set Plane := {v | 3/11 ≤ v 0 ∧ v 0 ≤ v 1 ∧ v 1 ≤ z v}

theorem closed : IsClosed region :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_apply 0) (continuous_apply 1)).inter
      (isClosed_le (continuous_apply 1) (by unfold z; fun_prop)))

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

theorem cost_nonneg {T : Tri} (h : T ∈ tiles (3/11)) (v : Plane) :
    0 ≤ (piece T).indicator price v := by
  by_cases e : v ∈ piece T
  · rw [indicator_of_mem e]
    obtain ⟨_,c⟩ := all_checked T h
    obtain ⟨w,hw,rfl⟩ := e
    obtain ⟨i,j,k,l,g⟩ := geometry c hw
    have s := l.trans_le g
    unfold price
    positivity
  · rw [indicator_of_notMem e]

def mass := ∫ v in region, price v

def parts := (tiles (3/11)).toFinset
def term (T : Tri) := (piece T).indicator price
def envelope (v : Plane) := ∑ T ∈ parts, term T v

theorem supported (T : Tri) (h : T ∈ parts) : Integrable (term T) := by
  obtain ⟨b,g⟩ := all_checked T (List.mem_toFinset.mp h)
  exact (integrable_indicator_iff (compact_piece T).measurableSet).mpr
    ((continuous_piece g).integrableOn_compact (compact_piece T))

theorem sandwich (v : Plane) :
    0 ≤ region.indicator price v ∧ region.indicator price v ≤ envelope v := by
  have h (T : Tri) (ht : T ∈ parts) : 0 ≤ term T v :=
    cost_nonneg (List.mem_toFinset.mp ht) v
  by_cases r : v ∈ region
  · obtain ⟨T,t,i⟩ := cover r
    have q : T ∈ parts := List.mem_toFinset.mpr t
    rw [indicator_of_mem r,←show term T v = price v from indicator_of_mem i price]
    exact ⟨h T q,Finset.single_le_sum h q⟩
  · rw [indicator_of_notMem r]
    exact ⟨le_rfl,Finset.sum_nonneg h⟩

theorem finite_mass : IntegrableOn price region := by
  have m : Measurable price := by unfold price level choice z; fun_prop
  apply (integrable_indicator_iff closed.measurableSet).mp
  apply (integrable_finsetSum parts supported).mono'
    (m.indicator closed.measurableSet).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_of_nonneg (sandwich v).1]
  exact (sandwich v).2

theorem total_le : mass ≤ (triplePrice:ℝ) := by
  have h : (tiles (3/11)).Nodup := by decide +kernel
  calc
    mass = ∫ v, region.indicator price v := (integral_indicator closed.measurableSet).symm
    _ ≤ ∫ v, ∑ T ∈ parts, term T v :=
      integral_mono ((integrable_indicator_iff closed.measurableSet).mpr finite_mass)
        (integrable_finsetSum parts supported) fun x => (sandwich x).2
    _ = ∑ T ∈ parts, ∫ v, term T v := integral_finsetSum parts supported
    _ ≤ ∑ T ∈ parts, (charge T:ℝ) := by
      apply Finset.sum_le_sum
      intro T ht
      rw [term,integral_indicator (compact_piece T).measurableSet]
      exact piece_cost (List.mem_toFinset.mp ht)
    _ = _ := by
      unfold parts triplePrice bill
      rw [←Rat.cast_sum,List.sum_toFinset charge h]

theorem triple_value : mass < 0.252633 := total_le.trans_lt triple_upper

#print axioms cover
#print axioms finite_mass
#print axioms triple_value

end
end Calculator.ChenBridge.Triangle
