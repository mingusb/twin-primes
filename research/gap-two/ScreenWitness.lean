import ScreenKernel

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Put mass A in the first bin or distribute B over the remaining n
bins in decreasing arithmetic progression. Both may have common mass U
at d=1. -/
def front (A U : ℝ) (i : ℕ) : ℝ :=
  (if i=0 then A else 0) + if i=1 then U else 0
def ramp (n : ℕ) (B U : ℝ) (i : ℕ) : ℝ :=
  (if i=0 then 0 else B/((n:ℝ)*(n+1)) * (2*(((n:ℝ)+1)-i))) + if i=1 then U else 0

variable {n : ℕ} {A B U : ℝ}

theorem show_front (p : 0 < n) (A U t : ℝ) :
    cosRead (n+1) (front A U) t = A + U*cos t := by
  simp [cosRead,front,add_mul,sum_add_distrib,ite_mul,p]

theorem show_ramp (p : 0 < n) (B U t : ℝ) :
    cosRead (n+1) (ramp n B U) t = B/((n:ℝ)*(n+1)) * (2*triangle n t) + U*cos t := by
  unfold cosRead ramp
  rw [sum_congr rfl (g:=fun i : ℕ =>
    (if i=0 then 0 else B/((n:ℝ)*(n+1)) * (2*(((n:ℝ)+1)-i))) * cos (i*t) +
    (if i=1 then U else 0) * cos (i*t)) (fun _ _ => add_mul _ _ _), sum_add_distrib]
  congr 1
  · rw [sum_range_succ',triangle,Finset.mul_sum,Finset.mul_sum]
    simp only [Nat.cast_zero,if_true,zero_mul,add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [if_neg (by omega),Nat.cast_add,Nat.cast_one]
    ring
  simp [ite_mul,p]

theorem sizes (p : 0 < n) (A B U : ℝ) :
    cosRead (n+1) (front A U) 0 = A+U ∧ cosRead (n+1) (ramp n B U) 0 = B+U := by
  have a : 0 < (n:ℝ) := by positivity
  rw [show_front p,show_ramp p,peak,Real.cos_zero,mul_one,div_mul_cancel₀ _ (by positivity)]
  exact ⟨rfl,rfl⟩

theorem between (p : 0 < n) (g : 0 ≤ B) (h : B ≤ A) (U t : ℝ) :
    0 ≤ cosRead (n+1) (front A U) t - cosRead (n+1) (ramp n B U) t ∧
    cosRead (n+1) (front A U) t - cosRead (n+1) (ramp n B U) t ≤ A+B/n := by
  have a : 0 < (n:ℝ) := by positivity
  obtain ⟨i,j⟩ := kernel n t
  have u : 0 ≤ B/((n:ℝ)*(n+1)) := by positivity
  rw [show_front p,show_ramp p,add_sub_add_right_eq_sub]
  have l := mul_le_mul_of_nonneg_left j u
  have v := mul_le_mul_of_nonneg_left i u
  rw [div_mul_cancel₀ _ (by positivity)] at l
  rw [show B/((n:ℝ)*(n+1)) * (-(n+1:ℝ)) = -(B/n) by field_simp] at v
  constructor <;> linarith only [l,v,h]

#print axioms show_front
#print axioms show_ramp
#print axioms sizes
#print axioms between
end
end GapTwo.Screen
