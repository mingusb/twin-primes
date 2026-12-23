import ScreenSample

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- A triangular cosine polynomial. Twice this sum plus n+1 is the
squared modulus of a geometric sum, i.e. the unnormalized Fejér kernel. -/
def triangle (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, ((n:ℝ)-i) * cos (((i:ℝ)+1)*t)

theorem next_triangle (n : ℕ) (t : ℝ) :
    triangle (n+1) t = triangle n t + ∑ i ∈ range (n+1), cos (((i:ℝ)+1)*t) := by
  rw [triangle,triangle,sum_range_succ,sum_range_succ (f:=fun i : ℕ => cos (((i:ℝ)+1)*t)),
    ←add_assoc,←sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · push_cast
    ring

theorem reflect_angles (n : ℕ) (t : ℝ) :
    ∑ i ∈ range n, cos ((n:ℝ)*t - i*t) =
      ∑ i ∈ range n, cos (((i:ℝ)+1)*t) := by
  rw [←sum_range_reflect (fun i => cos (((i:ℝ)+1)*t)) n]
  refine sum_congr rfl fun i m => ?_
  have j := mem_range.mp m
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

theorem squares (n : ℕ) (t : ℝ) :
    (∑ i ∈ range n, cos (i*t))^2 + (∑ i ∈ range n, sin (i*t))^2 =
       (n:ℝ) + 2 * ∑ j ∈ range n, ∑ i ∈ range j, cos (((i:ℝ)+1)*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ,←reflect_angles]
    simp only [cos_sub,sum_add_distrib,←Finset.mul_sum]
    push_cast
    linarith only [ih,sin_sq_add_cos_sq (n*t)]

theorem triangle_sum (n : ℕ) (t : ℝ) :
    (∑ j ∈ range (n+1), ∑ i ∈ range j, cos (((i:ℝ)+1)*t)) = triangle n t := by
  induction n with
  | zero => simp [triangle]
  | succ n ih => rw [sum_range_succ,ih,next_triangle]

theorem peak (n : ℕ) : 2*triangle n 0 = (n:ℝ)*(n+1) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [next_triangle]
    simp only [mul_zero,cos_zero,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_succ]
    linarith only [ih]

theorem kernel (n : ℕ) (t : ℝ) :
    -(n+1:ℝ) ≤ 2*triangle n t ∧ 2*triangle n t ≤ (n:ℝ)*(n+1) := by
  have u := squares (n+1) t
  rw [triangle_sum,Nat.cast_succ] at u
  have v := peak n
  constructor
  · linarith only [u,sq_nonneg (∑ i ∈ range (n+1), cos (i*t)),
      sq_nonneg (∑ i ∈ range (n+1), sin (i*t))]
  rw [←v]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i m => ?_) (by norm_num)
  simp only [mul_zero,cos_zero]
  exact mul_le_mul_of_nonneg_left (cos_le_one _) (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp m).le))

#print axioms squares
#print axioms triangle_sum
#print axioms kernel
end
end GapTwo.Screen
