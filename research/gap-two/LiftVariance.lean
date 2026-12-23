import LiftGrowth
import Mathlib.Algebra.Order.Chebyshev

/-! A consistency inequality in which the unknown count appears on
both sides. The contribution of every pair is first removed. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def misses (X : ℕ) := (primes X).filter (fun p => ¬ (p+2).Prime)

theorem split_misses (X : ℕ) (r : ℝ) :
    Soft.mass r X - (Soft.twins X).card =
    ∑ p ∈ misses X, r^(cardFactors (p+2)-1) := by
  simp only [Soft.mass,Tail.total,Soft.twins,misses,←sum_boole,
    ←sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases g : (p+2).Prime
  · simp [g,cardFactors_apply_prime]
  simp [g]

theorem count_misses (X : ℕ) :
    ((misses X).card:ℝ) = (primes X).card - ((Soft.twins X).card:ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (show (misses X).card + (Soft.twins X).card = (primes X).card by
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun n => (n+2).Prime))

theorem variance {X : ℕ} {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) :
    (Soft.mass r X - (Soft.twins X).card)^2 ≤
      2*r * ((primes X).card - ((Soft.twins X).card:ℝ)) *
      (Soft.mass (r/2) X - (Soft.twins X).card) := by
  rw [split_misses,split_misses,←count_misses,mul_comm (2*r),mul_assoc,Finset.mul_sum]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _))
  intro p v
  have l := index (mem_filter.mp v).2
  have u := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*r) (by linarith : 2*r ≤ 1) l
  rw [pow_one] at u
  rw [←pow_mul,mul_comm _ 2,pow_mul,show r^2=2*r*(r/2) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem variance_cell {X : ℕ} {r R a b P : ℝ}
    (w : 0 ≤ r) (h : r ≤ R) (u : R ≤ 1/2)
    (l : a ≤ Soft.mass r X) (t : Soft.mass (r/2) X ≤ b)
    (v : ((primes X).card:ℝ) ≤ P) :
    (max (a - ((Soft.twins X).card:ℝ)) 0)^2 ≤
      2*R * (P - ((Soft.twins X).card:ℝ)) * (b - ((Soft.twins X).card:ℝ)) := by
  have z {y : ℝ} (p : 0 ≤ y) : 0 ≤ Soft.mass y X - (Soft.twins X).card := by
    rw [split_misses]
    exact sum_nonneg (fun _ _ => by positivity)
  have s := w.trans h
  have c : 0 ≤ ((primes X).card:ℝ) - (Soft.twins X).card := by
    rw [←count_misses]
    positivity
  refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_sub l le_rfl) (z w)) 2).trans ?_
  exact (variance w (h.trans u)).trans (mul_le_mul
    (mul_le_mul (by linarith) (sub_le_sub v le_rfl) c (by positivity))
    (sub_le_sub t le_rfl) (z (by positivity)) (mul_nonneg (by positivity)
    (c.trans (sub_le_sub v le_rfl))))

#print axioms variance
#print axioms variance_cell
end
end GapTwo.Lift
