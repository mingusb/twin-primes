module
public import RootMesh

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Smooth residue-class discrepancy with a constant independent of the modulus.
The centered indicator is the discrete derivative of a bounded sawtooth.
The end terms vanish by support of the test function. -/
open MeasureTheory
variable {φ : Test} {L : ℝ}

def wt (φ : Test) (x n : ℕ) := φ.g (point x n)/x

theorem discrepancy {x : ℕ} (hx : 0 < x) (h : Lip φ L)
    (M : ℕ) (hm : 0 < M) (a : ℕ) :
    |sample (Ioc x (2*x)) (wt φ x) M a (fun _ => 1)-1/M| ≤ 2*L/x := by
  have xp : (0:ℝ) < x := by positivity
  have le : x ≤ 2*x := by omega
  let f := fun n => if n ≡ a [MOD M] then φ.g (point x n) else 0
  let g := fun n => phase M a n*φ.g (point x n)
  let j := fun n => ∫ t in point x n..point x (n+1), φ.g t
  have rw₁ : ∑ i ∈ Ico x (2*x), f (i+1) =
      ∑ n ∈ Ioc x (2*x), f n := by
    simp_rw [add_comm _ 1]
    rw [sum_Ico_add]
    congr 1
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  have lo : point x x = 1 := div_self xp.ne'
  have hi : point x (2*x) = 2 := by unfold point; push_cast; field_simp
  have rw₂ : ∑ i ∈ Ico x (2*x), (g (i+1)-g i) = 0 := by
    rw [sum_Ico_sub g le]
    simp only [g,hi,lo,(ends φ).1,(ends φ).2,mul_zero,sub_zero]
  have rw₃ : ∑ i ∈ Ico x (2*x), j i = 1 := by
    unfold j
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico le
      (fun _ _ => φ.smooth.continuous.intervalIntegrable _ _),lo,hi,mass_one]
  have r : |∑ i ∈ Ico x (2*x), (f (i+1)+(g (i+1)-g i)-(x:ℝ)/M*j i)| ≤ 2*L := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i u => tile hx hm a h i u)).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*x-x=x by omega]
    exact le_of_eq (by field_simp)
  rw [sum_sub_distrib,sum_add_distrib,rw₁,rw₂,← mul_sum,rw₃,add_zero,mul_one] at r
  have u : sample (Ioc x (2*x)) (wt φ x) M a (fun _ => 1) =
      (∑ n ∈ Ioc x (2*x), f n)/(x:ℝ) := by
    rw [sample,sum_filter,Finset.sum_div]
    apply sum_congr rfl
    intro n _
    simp only [wt,f,mul_one]
    split <;> simp
  rw [u,show (1:ℝ)/M=x/M/x by field_simp,← sub_div,abs_div,abs_of_pos xp]
  exact div_le_div_of_nonneg_right r xp.le

#print axioms discrepancy

end
end PrimeWindows.Gap.RootBasis
