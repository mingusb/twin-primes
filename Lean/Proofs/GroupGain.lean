module
public import GroupDomain

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def slope (w : ℝ) := min (48*w-17) (31-80*w)
def depth (w : ℝ) := min (1-w) ((2+3*w)/5)
def rebate (w : ℝ) := 131/2000 * max 0 (slope w)

theorem active {w : ℝ} (h : 0 < slope w) :
    17/48 < w ∧ w < 31/80 ∧ 49/80 < depth w ∧ depth w ≤ 5/8 := by
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  refine ⟨by linarith,by linarith,lt_min (by linarith) (by linarith),?_⟩
  rcases le_total w (3/8) with x|x
  · exact min_le_of_right_le (by linarith)
  · exact min_le_of_left_le (by linarith)

theorem savings {w g : ℝ} (h : 3.2655 ≤ g) :
    rebate w ≤ max 0 (g-2/depth w) := by
  by_cases s : 0 < slope w
  · obtain ⟨_,_,l,r⟩ := active s
    have e : slope w = 80*depth w-49 := by
      unfold slope depth
      rcases le_total w (3/8) with p|p
      · rw [min_eq_left (by linarith),min_eq_right (by linarith)]
        ring
      · rw [min_eq_right (by linarith),min_eq_left (by linarith)]
        ring
    rw [rebate,max_eq_right s.le,e]
    apply le_trans _ (le_max_right _ _)
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < depth w)]
    nlinarith only [l,r,mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr r),
      mul_le_mul_of_nonneg_right h (show 0 ≤ depth w by linarith)]
  · rw [rebate,max_eq_left (le_of_not_gt s),mul_zero]
    exact le_max_left _ _

theorem direct {w g : ℝ} (h : 3.2655 ≤ g) (s : 0 < slope w) :
    2/depth w ≤ g-rebate w := by
  have p : 0 < rebate w := by
    have := s.trans_le (le_max_right 0 _)
    unfold rebate
    positivity
  have u := savings (w:=w) h
  rw [max_eq_right (by
    rcases le_total 0 (g-2/depth w) with r|r
    · exact r
    · rw [max_eq_left r] at u
      exact (p.not_ge u).elim)] at u
  linarith only [u]

def chosen (x : V 3) :=
  max (max (rebate (rest x)) (rebate (x 0+x 1))) (max (rebate (x 0+x 2)) (rebate (x 1+x 2)))
def price (x : V 3) := chosen x/(x 0*x 1*x 2*rest x)

theorem pick (x : V 3) (i : ℕ) : rebate (eval (group i) x) ≤ chosen x := by
  rcases i with _|_|_|k <;> simp [group,chosen]

theorem pos_all {x : V 3} (h : x ∈ room) :
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < rest x :=
  ⟨lt_of_lt_of_le (by norm_num) (h.1.1 0),lt_of_lt_of_le (by norm_num) (h.1.1 1),
    lt_of_lt_of_le (by norm_num) (h.1.1 2),lt_of_lt_of_le (by norm_num) h.2⟩

theorem price_pos {x : V 3} (h : x ∈ room) : 0 ≤ price x := by
  obtain ⟨a,b,c,d⟩ := pos_all h
  unfold price chosen rebate
  positivity

theorem integrable : IntegrableOn price room volume := by
  apply ContinuousOn.integrableOn_compact compact_room
  unfold price
  apply ContinuousOn.div (f:=chosen) (g:=fun x : V 3 => x 0*x 1*x 2*rest x)
  · unfold chosen rebate slope rest
    fun_prop
  · unfold rest
    fun_prop
  · intro x hx
    obtain ⟨a,b,c,d⟩ := pos_all hx
    positivity

#print axioms savings

end
end Calculator.GroupPrice
