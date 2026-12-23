module
public import GapTraceFloor
public import GapEndpointMass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-! The cost of preserving the double integral along the two tested
coordinates. The masked profile and other kinds of upper bounds are
not covered by this obstruction. -/
namespace PrimeWindows.Gap.Trace
open Finset Classical
open scoped InnerProductSpace
noncomputable section

def volume : ℝ := 2*0.2866-0.14825-0.2866*Real.log (0.2866/0.14825)

theorem bound : volume ≤ 0.23602687 := by
  have t := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 2767/8697) (by norm_num) 8
  rw [show (1+2767/8697)/(1-2767/8697:ℝ) = 0.2866/0.14825 by norm_num] at t
  norm_num [sum_range_succ] at t
  unfold volume
  norm_num
  linarith only [t]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Take u to be the common trace, extended constantly on each
triangle. Its squared integral is at most one eighth the squared
trace norm because every such triangle has area at most 1/8. -/
theorem triangle {K u : H} {R : ℝ} (trace : ⟪K,u⟫_ℝ = R)
    (area : ⟪u,u⟫_ℝ ≤ R/8) : 8*R ≤ ⟪K,K⟫_ℝ := by
  have t := real_inner_self_nonneg (x := K - (8:ℝ) • u)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm K u,trace] at t
  linarith only [t,area]

theorem price {F : E} {v : Fin 34 → E} {I J R : ℝ} (s : Marginals F v volume I J R)
    (boundI : I ≤ 0.999999664309128073) (erased : 1.004420411563409463 ≤ J)
    {K u : H} (trace : ⟪K,u⟫_ℝ = R) (area : ⟪u,u⟫_ℝ ≤ R/8) :
    0.00550296253 < ⟪K,K⟫_ℝ := by
  have p := s.projection 1.00442075
  have nn : 0 ≤ J := le_trans (by norm_num) erased
  linarith only [p,boundI,erased,triangle trace area,mul_le_mul_of_nonneg_right bound nn]

theorem ratios {C : ℝ} (h : 0.00550296253 < C) :
    883*Bare.Price.cost1 < C ∧ 469*Bare.Price.cost2 < C := by
  unfold Bare.Price.cost1 Bare.Price.cost2
  constructor <;> linarith only [h]

#print axioms bound
#print axioms triangle
#print axioms price
#print axioms ratios
end
end PrimeWindows.Gap.Trace
