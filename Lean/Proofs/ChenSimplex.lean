module
public import ChenLogs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! Integration of barycentric interpolation on the reference triangle.
The result will be transported to the five rational triangles by an
actual change of variables in Lebesgue integrals. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set
noncomputable section

abbrev Plane := Fin 2 → ℝ
def base : Set Plane := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}
def blend (a b c : ℝ) (v : Plane) := a + (b-a)*v 0 + (c-a)*v 1




end
end Calculator.ChenBridge.Triangle
