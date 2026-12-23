import MirrorSuffix

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

def deviation (d p : ℕ) := (if d ∣ p+2 then (1:ℝ) else 0) - (d.totient:ℝ)⁻¹
def errorAt (w : ℕ → ℝ) (X d : ℕ) := ∑ p ∈ primes X, w p * deviation d p

theorem expand {X Y : ℕ} (l : X ≤ Y) (d : ℕ) :
    debt X Y d = ∑ p ∈ primes X, if Y < p then deviation d p else 0 := by
  have j : ((primes X).filter (Y < ·)) = last X Y := by
    ext k
    simp only [primes,last,mem_filter,mem_Ioc]
    exact ⟨fun i => ⟨⟨i.2,i.1.1.2⟩,i.1.2⟩,fun i => ⟨⟨⟨l.trans_lt i.1.1,i.1.2⟩,i.2⟩,i.1.1⟩⟩
  rw [←sum_filter,j,debt,hits]
  simp only [deviation,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem summation (w : ℕ → ℝ) (X d : ℕ) :
    errorAt w X d = w X * debt X X d +
      ∑ Y ∈ Ico X (2*X), (w (Y+1) - w Y) * debt X Y d := by
  rw [sum_congr rfl (fun Y i => congrArg ((w (Y+1) - w Y) * ·)
    (expand (mem_Ico.mp i).1 d)), expand le_rfl d]
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := Ico X (2*X)), ←sum_add_distrib,errorAt]
  apply sum_congr rfl
  intro p m
  obtain ⟨h,u⟩ := mem_Ioc.mp (mem_filter.mp m).1
  have e : ((Ico X (2*X)).filter (· < p)) = Ico X p := by
    ext Y
    simp only [mem_filter,mem_Ico]
    omega
  simp_rw [mul_ite,mul_zero]
  rw [if_pos h,←sum_filter,e,←sum_mul,sum_Ico_sub w h.le]
  ring

theorem by_parts {w : ℕ → ℝ} {X d : ℕ} (p : 0 < d) (h : d ≤ X) (o : Odd d)
    (m : Monotone w) (u : 0 ≤ w X) : |errorAt w X d| ≤ w (2*X) * toll X d := by
  rw [summation]
  have v := suffix (X:=X) (Y:=X) (by omega) p h o
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg u]
  have b : |∑ Y ∈ Ico X (2*X), (w (Y+1) - w Y) * debt X Y d| ≤
      ∑ Y ∈ Ico X (2*X), (w (Y+1) - w Y) * toll X d := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y i => ?_)
    obtain ⟨a,l⟩ := mem_Ico.mp i
    have g := sub_nonneg.mpr (m (Nat.le_succ Y))
    rw [abs_mul,abs_of_nonneg g]
    exact mul_le_mul_of_nonneg_left (suffix l.le p (h.trans a) o) g
  rw [←sum_mul,sum_Ico_sub w (by omega)] at b
  linarith only [mul_le_mul_of_nonneg_left v u,b]

#print axioms summation
#print axioms by_parts
end
end GapTwo.Mirror
