import ScreenStrideGoal

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

/-- Observed and model counts for one divisibility condition after exclusion. -/
def census (P : Finset ℕ) (X d : ℕ) : ℝ :=
  ∑ p ∈ admitted (modulus P) X, if d ∣ p+2 then 1 else 0

def main (P : Finset ℕ) (X d : ℕ) : ℝ :=
  (primes X).card * V P * (d.totient:ℝ)⁻¹

def loss (P : Finset ℕ) (X d : ℕ) : ℝ := |mu d| * |census P X d - main P X d|

def cost (P : Finset ℕ) (D X : ℕ) :=
  ∑ d ∈ outer (modulus P) D, loss P X d

theorem expand (P : Finset ℕ) (D X : ℕ) (u : ℕ → ℝ) :
    hits (modulus P) D X u - quoteAt P D X u =
      ∑ d ∈ outer (modulus P) D, u d * (census P X d - main P X d) := by
  simp only [hits,mask,quoteAt,center]
  rw [sum_comm,Finset.mul_sum,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sub,census,Finset.mul_sum,main]
  congr 1
  · refine sum_congr rfl fun _ _ => ?_
    split <;> simp
  · ring

theorem norm (P : Finset ℕ) (D X : ℕ) :
    ∃ u, bounded u ∧ cost P D X = hits (modulus P) D X u - quoteAt P D X u := by
  let u := fun d => if census P X d < main P X d then -|mu d| else |mu d|
  refine ⟨u,fun d => by dsimp [u];split <;> simp,?_⟩
  rw [expand]
  refine sum_congr rfl fun d _ => ?_
  dsimp only [u,loss]
  split
  next h => rw [abs_of_neg (sub_neg.mpr h),neg_mul,mul_neg]
  next h => rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]

theorem major {u : ℕ → ℝ} (P : Finset ℕ) (D X : ℕ) (b : bounded u) :
    |hits (modulus P) D X u - quoteAt P D X u| ≤ cost P D X := by
  rw [expand]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (b d) (abs_nonneg _)

theorem first (P : Finset ℕ) (X : ℕ) :
    cost P 1 X = |((admitted (modulus P) X).card:ℝ) - (primes X).card * V P| := by
  rw [cost,(one_term (modulus P) 0).1]
  simp [loss,census,main,mu]

#print axioms expand
#print axioms norm
#print axioms major
#print axioms first
end
end GapTwo.Ladder
