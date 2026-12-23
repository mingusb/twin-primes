module
public import Boundary

@[expose] public section


/-! All misses now pay, including two prime factors. The affine
alternative needs only the same two moments as the earlier score. -/
namespace GapTwo.Every
open Strip Filter Real Finset Classical
open ArithmeticFunction hiding log
noncomputable section

def geometric (r : ℝ) (k : ℕ) := if k = 1 then 1 else -r^(k-1)
def score (r : ℝ) := Tail.total (geometric r)

theorem geometric_eq (r : ℝ) (X : ℕ) :
    score r X = 2*((Soft.twins X).card:ℝ) - Soft.mass r X := by
  rw [score,Tail.total,Soft.twins,←sum_boole,Finset.mul_sum,Soft.mass,Tail.total,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [←cardFactors_eq_one_iff_prime,geometric]
  generalize cardFactors (p+2) = k
  by_cases b : k = 1
  · subst k
    norm_num
  simp [b]




#print axioms geometric_eq
end
end GapTwo.Every
