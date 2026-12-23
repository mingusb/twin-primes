import ChenSimplex

/-! Change of variables from the reference triangle, with its Jacobian
computed from the same rational vertices as the calculator. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def xy (p : Pt) : Plane := ![(p.1:ℝ),(p.2:ℝ)]
def mat (T : Tri) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(T.2.1.1:ℝ)-T.1.1, (T.2.2.1:ℝ)-T.1.1;
     (T.2.1.2:ℝ)-T.1.2, (T.2.2.2:ℝ)-T.1.2]

def jac (T : Tri) : ℚ :=
  (T.2.1.1-T.1.1)*(T.2.2.2-T.1.2)-(T.2.1.2-T.1.2)*(T.2.2.1-T.1.1)

def lin (T : Tri) : Plane →L[ℝ] Plane := (mat T).toLin'.toContinuousLinearMap
def chart (T : Tri) (v : Plane) : Plane := xy T.1 + lin T v
def piece (T : Tri) := chart T '' base

theorem coordinates (T : Tri) (v : Plane) :
    chart T v = ![blend T.1.1 T.2.1.1 T.2.2.1 v,blend T.1.2 T.2.1.2 T.2.2.2 v] := by
  ext i
  fin_cases i <;>
    simp [chart,lin,mat,xy,blend,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_two]
    <;> ring

theorem determinant (T : Tri) : (lin T).det = jac T := by
  change LinearMap.det (mat T).toLin' = _
  rw [LinearMap.det_toLin', Matrix.det_fin_two]
  simp [mat,jac]
  ring

theorem continuous (T : Tri) : Continuous (chart T) :=
  continuous_const.add (lin T).continuous

theorem compact_piece (T : Tri) : IsCompact (piece T) := compact.image (continuous T)

theorem inject (T : Tri) (h : jac T ≠ 0) : Function.Injective (chart T) := by
  have e : LinearMap.det (mat T).toLin' ≠ 0 :=
    (determinant T).trans_ne (Rat.cast_ne_zero.mpr h)
  intro x y eq
  exact ((mat T).toLin'.equivOfDetNeZero e).injective (add_left_cancel eq)

theorem transport (T : Tri) (hn : jac T ≠ 0) (g : Plane → ℝ) :
    (∫ x in piece T, g x) = |(jac T:ℝ)| * ∫ v in base, g (chart T v) := by
  have hd (v : Plane) (_ : v ∈ base) :
      HasFDerivWithinAt (chart T) (lin T) base v :=
    ((lin T).hasFDerivAt.const_add (xy T.1)).hasFDerivWithinAt
  unfold piece
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume compact.measurableSet hd
      (inject T hn).injOn g]
  simp only [determinant,smul_eq_mul,integral_const_mul]

def interpolant (T : Tri) : Plane → ℝ := blend (weight T.1) (weight T.2.1) (weight T.2.2)

theorem bound (T : Tri) (hn : jac T ≠ 0) (g : Plane → ℝ)
    (cg : ContinuousOn g (piece T))
    (h : ∀ v ∈ base, g (chart T v) ≤ interpolant T v) :
    (∫ x in piece T, g x) ≤ (charge T:ℝ) := by
  rw [transport T hn g]
  have hc : ContinuousOn (fun v => g (chart T v)) base :=
    cg.comp (continuous T).continuousOn (fun v hv => mem_image_of_mem _ hv)
  have ic : Continuous (interpolant T) := by unfold interpolant blend; fun_prop
  have r := setIntegral_mono_on (hc.integrableOn_compact compact (μ:=volume))
    (ic.continuousOn.integrableOn_compact compact) compact.measurableSet h
  refine (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans_eq ?_
  rw [interpolant,mean]
  unfold jac charge
  push_cast
  ring

#print axioms bound
end
end Calculator.ChenBridge.Triangle
