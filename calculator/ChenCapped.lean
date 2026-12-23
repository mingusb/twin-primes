import ChenPrices

/-! At a cutoff τ, the minimum of the admissible local level and τ
dominates the blend of the capped vertex levels. -/
namespace Calculator.ChenBridge.Triangle.Capped
open MeasureTheory Set Aggregate.Price
noncomputable section

def value (τ : ℚ) (v : Plane) := 2/(v 0*v 1*z v*min (level v) (τ:ℝ))
def ceiling (τ : ℚ) (T : Tri) :=
  blend (localLevel τ T.1) (localLevel τ T.2.1) (localLevel τ T.2.2)

variable {v : Plane}

theorem capped_geometry {τ : ℚ} (hτ : 0 < τ) {T : Tri} {b : Bool}
    (c : checked T b) (h : v ∈ base) :
    0 < chart T v 0 ∧ 0 < chart T v 1 ∧ 0 < z (chart T v) ∧
    0 < ceiling τ T v ∧ ceiling τ T v ≤ min (level (chart T v)) (τ:ℝ) := by
  obtain ⟨i,j,k,_,l⟩ := geometry c h
  have lo {p : Pt} (g : good b p) : 0 < (localLevel τ p:ℝ) :=
    Rat.cast_pos.mpr (lt_min g.2.2.2.1 hτ)
  have lp (p : Pt) : (localLevel τ p:ℝ) ≤ (maxLevel p:ℝ) := Rat.cast_le.mpr (min_le_left _ _)
  have rp (p : Pt) : (localLevel τ p:ℝ) ≤ (τ:ℝ) := Rat.cast_le.mpr (min_le_right _ _)
  refine ⟨i,j,k,blend_pos h (lo c.2.1) (lo c.2.2.1) (lo c.2.2.2),
    le_min ((convex h (lp T.1) (lp T.2.1) (lp T.2.2)).trans l) ?_⟩
  exact (convex h (rp T.1) (rp T.2.1) (rp T.2.2)).trans_eq (by simp [blend])

def interpolant (τ : ℚ) (T : Tri) : Plane → ℝ := blend (vertex τ T.1) (vertex τ T.2.1) (vertex τ T.2.2)

theorem bound (τ : ℚ) (T : Tri) (hn : jac T ≠ 0) (g : Plane → ℝ)
    (cg : ContinuousOn g (piece T))
    (h : ∀ v ∈ base, g (chart T v) ≤ interpolant τ T v) :
    (∫ x in piece T, g x) ≤ (cost τ T:ℝ) := by
  rw [transport T hn g]
  have hc : ContinuousOn (fun v => g (chart T v)) base :=
    cg.comp (continuous T).continuousOn (fun v hv => mem_image_of_mem _ hv)
  have ic : Continuous (interpolant τ T) := by unfold interpolant blend; fun_prop
  have r := setIntegral_mono_on (hc.integrableOn_compact compact (μ:=volume))
    (ic.continuousOn.integrableOn_compact compact) compact.measurableSet h
  refine (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans_eq ?_
  rw [interpolant,mean]
  unfold cost
  push_cast
  ring

def linearized (τ : ℚ) (x y z d : ℝ) (p : Pt) :=
  (5 - (p.1:ℝ)/x - (p.2:ℝ)/y - Triangle.z (xy p)/z - (localLevel τ p:ℝ)/d)*(2/(x*y*z*d))

theorem comparison {τ : ℚ} (hτ : 0 < τ) {p : Pt} {b : Bool} (g : good b p) {x y z d : ℝ}
    (a : 0 < x) (u : 0 < y) (c : 0 < z) (e : 0 < d) :
    linearized τ x y z d p ≤ (vertex τ p:ℝ) := by
  obtain ⟨i,j,k,l,_⟩ := real_good g
  have hw : (vertex τ p:ℝ) =
      2/((p.1:ℝ)*p.2*Triangle.z (xy p)*(localLevel τ p:ℝ)) := by
    change ((2/(p.1*p.2*(1-p.1-p.2)*localLevel τ p):ℚ):ℝ) = _
    push_cast
    rfl
  rw [hw]
  exact Products.support a u c e i j k (by simpa [localLevel] using lt_min l (Rat.cast_pos.mpr hτ : (0:ℝ) < τ))

theorem affine (τ : ℚ) (T : Tri) (v : Plane) (x y z d : ℝ) :
    blend (linearized τ x y z d T.1) (linearized τ x y z d T.2.1)
      (linearized τ x y z d T.2.2) v =
      (5-chart T v 0/x-chart T v 1/y-Triangle.z (chart T v)/z-ceiling τ T v/d)*(2/(x*y*z*d)) := by
  rw [←blend_z,←blend_x,←blend_y]
  unfold linearized ceiling blend
  ring

theorem dominates {τ : ℚ} (hτ : 0 < τ) {T : Tri} {b : Bool} (c : checked T b) (h : v ∈ base) :
    value τ (chart T v) ≤ interpolant τ T v := by
  obtain ⟨i,j,k,l,g⟩ := capped_geometry hτ c h
  have t := convex h (comparison hτ c.2.1 i j k l) (comparison hτ c.2.2.1 i j k l)
    (comparison hτ c.2.2.2 i j k l)
  rw [affine,div_self i.ne',div_self j.ne',div_self k.ne',div_self l.ne',
      show (5:ℝ)-1-1-1-1 = 1 by norm_num,one_mul] at t
  unfold value
  exact (div_le_div₀ (by norm_num) le_rfl (by positivity)
    (mul_le_mul_of_nonneg_left g (by positivity))).trans t

theorem continuous_piece {τ : ℚ} (hτ : 0 < τ) {T : Tri} {b : Bool} (c : checked T b) :
    ContinuousOn (value τ) (piece T) := by
  rintro _ ⟨v,h,rfl⟩
  obtain ⟨i,j,k,l,g⟩ := capped_geometry hτ c h
  apply ContinuousAt.continuousWithinAt
  have r := l.trans_le g
  have d : Continuous (fun x : Plane => x 0*x 1*z x*min (level x) (τ:ℝ)) := by
    unfold level choice z
    fun_prop
  exact continuousAt_const.div d.continuousAt (mul_ne_zero
    (mul_ne_zero (mul_ne_zero i.ne' j.ne') k.ne') r.ne')

theorem piece_cost {τ : ℚ} (hτ : 0 < τ) {T : Tri} {b : Bool} (c : checked T b) :
    (∫ x in piece T, value τ x) ≤ (cost τ T:ℝ) :=
  bound τ T c.1 (value τ) (continuous_piece hτ c) fun _ e => dominates hτ c e

#print axioms piece_cost

end
end Calculator.ChenBridge.Triangle.Capped
