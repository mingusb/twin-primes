module
public import ChenSimplex

@[expose] public section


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








end
end Calculator.ChenBridge.Triangle
