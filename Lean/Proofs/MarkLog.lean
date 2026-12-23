module
public import ShiftMarks
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! The normalized linear sieve function on 3 ≤ s ≤ 24/7.
For z = s-3 its correction is the integral of log(1+z)/(2+z).
An odd Taylor upper bound keeps the direction required for a penalty. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section

def alternating : List ℝ := [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1]
def coefficients : List ℝ :=
  [0,1/2,-1/2,5/12,-1/3,4/15,-13/60,151/840,-16/105,83/630,-73/630,1433/13860,-647/6930,15341/180180]
def remnant (z : ℝ) := prim alternating 0 z - log (1+z)

set_option maxHeartbeats 1700000 in
theorem remnant_deriv {z : ℝ} (l : 0 ≤ z) :
    HasDerivAt remnant (z^13/(1+z)) z := by
  have h := (derivative alternating z 0).sub
    (((hasDerivAt_id' z).const_add 1).log (by positivity))
  convert h using 1
  · rfl
  have p : 0 < 1+z := by positivity
  norm_num [alternating,value]
  field_simp
  ring

theorem log_majorant {z : ℝ} (p : 0 ≤ z) :
    log (1+z) ≤ prim alternating 0 z := by
  have d : DifferentiableOn ℝ remnant (Set.Icc 0 z) :=
    fun _ h => (remnant_deriv h.1).differentiableAt.differentiableWithinAt
  have m := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) z) d.continuousOn
    (d.mono interior_subset) (fun x hx => by
      have h : 0 ≤ x := (show x ∈ Set.Icc 0 z from interior_subset hx).1
      rw [(remnant_deriv h).deriv]
      positivity)
  have l := m (Set.left_mem_Icc.mpr p) (Set.right_mem_Icc.mpr p) p
  rw [show remnant 0 = 0 by norm_num [remnant,alternating,prim],remnant] at l
  exact sub_nonneg.mp l

def density (u : ℝ) := log (1+max u 0)/(2+max u 0)
def correction (z : ℝ) := ∫ u in (0:ℝ)..z, density u

theorem density_pos {u : ℝ} (p : 0 ≤ u) :
    density u = log (1+u)/(2+u) := by rw [density,max_eq_left p]

theorem density_cont : Continuous density := by
  have h : Continuous (fun u : ℝ => max u 0) := by fun_prop
  exact ((continuous_const.add h).log (fun x => by
    change 1 + max x 0 ≠ 0
    linarith [le_max_right x (0:ℝ)] )).div (continuous_const.add h)
      (fun x => by change 2 + max x 0 ≠ 0; linarith [le_max_right x (0:ℝ)])

theorem correction_cont : Continuous correction :=
  intervalIntegral.continuous_primitive (fun a b => density_cont.intervalIntegrable a b) 0

set_option maxHeartbeats 2400000 in
theorem majorant_id (u : ℝ) :
    value coefficients 0 u * (2+u) = prim alternating 0 u + 15341/180180*u^14 := by
  norm_num [coefficients,alternating,value,prim]
  ring

theorem correction_bound {z : ℝ} (p : 0 ≤ z) :
    correction z ≤ prim coefficients 0 z := by
  have i := (cont coefficients 0).intervalIntegrable (μ:=volume) 0 z
  have f : ∀ u ∈ Set.Icc 0 z, density u ≤ value coefficients 0 u := by
    intro u hu
    have a := hu.1
    rw [density_pos a,div_le_iff₀ (by positivity),majorant_id]
    exact (log_majorant a).trans (le_add_of_nonneg_right (by positivity))
  have q := intervalIntegral.integral_mono_on p (density_cont.intervalIntegrable 0 z) i f
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative coefficients x 0) i,
    show prim coefficients 0 0 = 0 by norm_num [coefficients,prim],sub_zero] at q
  exact q

#print axioms correction_bound

end
end PrimeWindows.Benchmark.Marked
