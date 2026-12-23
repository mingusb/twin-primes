import ChenLogs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration of barycentric interpolation on the reference triangle.
The result will be transported to the five rational triangles by an
actual change of variables in Lebesgue integrals. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set
noncomputable section

abbrev Plane := Fin 2 → ℝ
def base : Set Plane := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}
def blend (a b c : ℝ) (v : Plane) := a + (b-a)*v 0 + (c-a)*v 1

theorem compact : IsCompact base := by
  have c : IsClosed base :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  apply (isCompact_Icc (a:=(0:Plane)) (b:=(1:Plane))).of_isClosed_subset c
  rintro v ⟨a,b,h⟩
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

theorem integrate_slices (f : Plane → ℝ) (cf : ContinuousOn f base) :
    (∫ v in base, f v) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1-x, f ![x,y] := by
  let e := (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm
  have m : MeasurePreserving e := (volume_preserving_finTwoArrow ℝ).symm _
  let g := base.indicator f
  have hi : Integrable g := (integrable_indicator_iff compact.measurableSet).mpr
    (cf.integrableOn_compact compact)
  rw [←integral_indicator compact.measurableSet,←m.integral_comp' g]
  change (∫ p, (g ∘ e) p ∂(volume.prod volume)) = _
  rw [integral_prod _ (m.integrable_comp_of_integrable hi),
    intervalIntegral.integral_of_le (by norm_num), ←integral_Icc_eq_integral_Ioc,
    ←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y : ℝ, base.indicator f ![x,y]) = _
  by_cases h : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem h]
    rw [intervalIntegral.integral_of_le (by linarith [h.2]), ←integral_Icc_eq_integral_Ioc,
      ←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with y
    have e' : ![x,y] ∈ base ↔ y ∈ Icc (0:ℝ) (1-x) := by
      simp [base,h.1,le_sub_iff_add_le']
    simp only [indicator,e']
  · rw [indicator_of_notMem h]
    have s : ∀ y : ℝ, ![x,y] ∉ base := by
      intro y hy
      simp only [base,mem_ofPred_eq,Matrix.cons_val_zero,Matrix.cons_val_one] at hy
      apply h
      exact ⟨hy.1,by linarith⟩
    simp only [fun y => indicator_of_notMem (s y) f,integral_zero]

theorem mean (a b c : ℝ) :
    (∫ v in base, blend a b c v) = (a+b+c)/6 := by
  rw [integrate_slices _ (by unfold blend; fun_prop)]
  have h (x : ℝ) :
      (∫ y in (0:ℝ)..1-x, blend a b c ![x,y]) =
      (a+c)/2 + (b-a-c)*x + ((a+c)/2-b)*x^2 := by
    simp only [blend,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,integral_id,integral_pow,smul_eq_mul]
  push_cast
  ring

#print axioms mean
end
end Calculator.ChenBridge.Triangle
