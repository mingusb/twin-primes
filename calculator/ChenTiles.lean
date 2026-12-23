import ChenChart

/-! Certify one common choice of the distinguished prime on a whole
triangle from rational tests at its three vertices. We only need the
chosen level to be admissible inside, not to be the maximum there. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def maxLevel (p : Pt) :=
  max (atPrime p.1) (max (atPrime p.2) (atPrime (1-p.1-p.2)))

def good (last : Bool) (p : Pt) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ 0 < 1-p.1-p.2 ∧ 0 < maxLevel p ∧
    maxLevel p ≤ atPrime (if last then 1-p.1-p.2 else p.2)

def checked (T : Tri) (last : Bool) : Prop :=
  jac T ≠ 0 ∧ good last T.1 ∧ good last T.2.1 ∧ good last T.2.2

instance (p : Pt) (b : Bool) : Decidable (good b p) := by unfold good; infer_instance
instance (T : Tri) (b : Bool) : Decidable (checked T b) := by unfold checked; infer_instance

theorem all_checked (T : Tri) (h : T ∈ tiles (3/11)) : ∃ b, checked T b := by
  simp only [tiles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨true,by decide +kernel⟩
  · exact ⟨true,by decide +kernel⟩
  · exact ⟨true,by decide +kernel⟩
  · exact ⟨true,by decide +kernel⟩
  · exact ⟨false,by decide +kernel⟩

def choice (s : ℝ) := min (1-s) ((2+3*s)/5)
def z (v : Plane) := 1-v 0-v 1
def level (v : Plane) := max (choice (v 0)) (max (choice (v 1)) (choice (z v)))
def price (v : Plane) := 2/(v 0 * v 1 * z v * level v)
def pick (b : Bool) (v : Plane) := if b then z v else v 1
def height (T : Tri) := blend (maxLevel T.1) (maxLevel T.2.1) (maxLevel T.2.2)

theorem real_good {p : Pt} {b : Bool} (g : good b p) :
    0 < (p.1:ℝ) ∧ 0 < (p.2:ℝ) ∧ 0 < z (xy p) ∧ 0 < (maxLevel p:ℝ) ∧
       (maxLevel p:ℝ) ≤ choice (pick b (xy p)) := by
  obtain ⟨u,v,w,d,l⟩ := g
  refine ⟨Rat.cast_pos.mpr u,Rat.cast_pos.mpr v,?_,Rat.cast_pos.mpr d,?_⟩
  · have i := Rat.cast_pos (K:=ℝ) |>.mpr w
    push_cast at i
    exact i
  · have i := Rat.cast_le (K:=ℝ) |>.mpr l
    cases b <;> simp [atPrime,pick,choice,z,xy] at i ⊢ <;> exact i

variable {v : Plane}
theorem convex (h : v ∈ base) {x y z a b c : ℝ}
    (l : x ≤ a) (m : y ≤ b) (r : z ≤ c) : blend x y z v ≤ blend a b c v := by
  have p : 0 ≤ 1-v 0-v 1 := by linarith [h.2.2]
  have s := mul_le_mul_of_nonneg_left l p
  have t := mul_le_mul_of_nonneg_left m h.1
  have u := mul_le_mul_of_nonneg_left r h.2.1
  unfold blend
  linarith

theorem blend_pos (h : v ∈ base) {x y w : ℝ}
    (l : 0 < x) (m : 0 < y) (r : 0 < w) : 0 < blend x y w v := by
  let d := min x (min y w)
  have p : 0 < d := lt_min l (lt_min m r)
  have f : blend d d d v ≤ blend x y w v :=
    convex h (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  simpa [blend] using lt_of_lt_of_le (show 0 < blend d d d v by simpa [blend] using p) f

theorem choice_blend (h : v ∈ base) {x y z a b c : ℝ}
    (l : x ≤ choice a) (m : y ≤ choice b) (r : z ≤ choice c) :
    blend x y z v ≤ choice (blend a b c v) := by
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp l
  obtain ⟨m₁,m₂⟩ := le_min_iff.mp m
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp r
  exact le_min ((convex h l₁ m₁ r₁).trans_eq (by unfold blend; ring))
    ((convex h l₂ m₂ r₂).trans_eq (by unfold blend; ring))

theorem blend_x (T : Tri) (v : Plane) :
    blend T.1.1 T.2.1.1 T.2.2.1 v = chart T v 0 := by rw [coordinates]; rfl

theorem blend_y (T : Tri) (v : Plane) :
    blend T.1.2 T.2.1.2 T.2.2.2 v = chart T v 1 := by rw [coordinates]; rfl

theorem blend_z (T : Tri) (v : Plane) :
    blend (z (xy T.1)) (z (xy T.2.1)) (z (xy T.2.2)) v = z (chart T v) := by
  rw [coordinates]
  simp [blend,z,xy]
  ring

theorem blend_pick (T : Tri) (v : Plane) (b : Bool) :
    blend (pick b (xy T.1)) (pick b (xy T.2.1)) (pick b (xy T.2.2)) v =
    pick b (chart T v) := by
  cases b
  · exact blend_y T v
  · exact blend_z T v

theorem geometry {T : Tri} {b : Bool} (c : checked T b) (h : v ∈ base) :
    0 < chart T v 0 ∧ 0 < chart T v 1 ∧ 0 < z (chart T v) ∧
    0 < height T v ∧ height T v ≤ level (chart T v) := by
  obtain ⟨a1,a2,a3,a4,a5⟩ := real_good c.2.1
  obtain ⟨b1,b2,b3,b4,b5⟩ := real_good c.2.2.1
  obtain ⟨c1,c2,c3,c4,c5⟩ := real_good c.2.2.2
  refine ⟨(blend_pos h a1 b1 c1).trans_eq (blend_x T v),
    (blend_pos h a2 b2 c2).trans_eq (blend_y T v),
    (blend_pos h a3 b3 c3).trans_eq (blend_z T v),
    blend_pos h a4 b4 c4,?_⟩
  have j := choice_blend h a5 b5 c5
  rw [blend_pick] at j
  apply j.trans
  cases b
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

def linearized (x y z d : ℝ) (p : Pt) :=
  (5 - (p.1:ℝ)/x - (p.2:ℝ)/y - Triangle.z (xy p)/z - (maxLevel p:ℝ)/d)*(2/(x*y*z*d))

theorem comparison {p : Pt} {b : Bool} (g : good b p) {x y z d : ℝ}
    (a : 0 < x) (u : 0 < y) (c : 0 < z) (e : 0 < d) :
    linearized x y z d p ≤ (weight p:ℝ) := by
  obtain ⟨i,j,k,l,_⟩ := real_good g
  have hw : (weight p:ℝ) =
      2/((p.1:ℝ)*p.2*Triangle.z (xy p)*(maxLevel p:ℝ)) := by
    change ((2/(p.1*p.2*(1-p.1-p.2)*maxLevel p):ℚ):ℝ) = _
    push_cast
    rfl
  rw [hw]
  exact Products.support a u c e i j k l

theorem affine (T : Tri) (v : Plane) (x y z d : ℝ) :
    blend (linearized x y z d T.1) (linearized x y z d T.2.1)
      (linearized x y z d T.2.2) v =
      (5-chart T v 0/x-chart T v 1/y-Triangle.z (chart T v)/z-height T v/d)*(2/(x*y*z*d)) := by
  rw [←blend_z,←blend_x,←blend_y]
  unfold linearized height blend
  ring

theorem dominates {T : Tri} {b : Bool} (c : checked T b) (h : v ∈ base) :
    price (chart T v) ≤ interpolant T v := by
  obtain ⟨i,j,k,l,g⟩ := geometry c h
  have t := convex h (comparison c.2.1 i j k l) (comparison c.2.2.1 i j k l)
    (comparison c.2.2.2 i j k l)
  rw [affine,div_self i.ne',div_self j.ne',div_self k.ne',div_self l.ne',
      show (5:ℝ)-1-1-1-1 = 1 by norm_num,one_mul] at t
  unfold price
  exact (div_le_div₀ (by norm_num) le_rfl (by positivity)
    (mul_le_mul_of_nonneg_left g (by positivity))).trans t

theorem continuous_piece {T : Tri} {b : Bool} (c : checked T b) :
    ContinuousOn price (piece T) := by
  rintro _ ⟨v,h,rfl⟩
  obtain ⟨i,j,k,l,g⟩ := geometry c h
  apply ContinuousAt.continuousWithinAt
  have r := l.trans_le g
  have d : Continuous (fun x : Plane => x 0*x 1*z x*level x) := by
    unfold level choice z
    fun_prop
  exact continuousAt_const.div d.continuousAt (mul_ne_zero
    (mul_ne_zero (mul_ne_zero i.ne' j.ne') k.ne') r.ne')

theorem piece_cost {T : Tri} (h : T ∈ tiles (3/11)) :
    (∫ x in piece T, price x) ≤ (charge T:ℝ) := by
  obtain ⟨_,c⟩ := all_checked T h
  exact bound T c.1 price (continuous_piece c) fun _ e => dominates c e

#print axioms piece_cost

end
end Calculator.ChenBridge.Triangle
