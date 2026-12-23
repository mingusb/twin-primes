import TailReward
import Shared

/-! One score for every multiplicity.  Its unnormalized sum is a
comparison of two tilted moments, neither of which contains the
predicate "the neighbor is prime".  Factoring it still reveals that
predicate. -/
namespace GapTwo.Soft
open Strip Finset Filter
open ArithmeticFunction hiding log
noncomputable section

def weight (r : ℝ) (k : ℕ) : ℝ := (2 - k : ℝ) * r^(k-1)
def mass (r : ℝ) (X : ℕ) := Tail.total (fun k => r^(k-1)) X
def first (r : ℝ) (X : ℕ) := Tail.total (fun k => k * r^(k-1)) X
def score (r : ℝ) (X : ℕ) := Tail.total (weight r) X
def twins (X : ℕ) := (primes X).filter fun p => Nat.Prime (p+2)

theorem tilt (r : ℝ) (X : ℕ) : score r X = 2 * mass r X - first r X := by
  simp only [score, Tail.total, weight, mass, first, sub_mul, sum_sub_distrib,
    ←Finset.mul_sum]

theorem minorant {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    weight r (cardFactors (p+2)) ≤ if Nat.Prime (p+2) then (1:ℝ) else 0 := by
  have i := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  by_cases a : (p+2).Prime
  · simp [a,weight,cardFactors_eq_one_iff_prime.mpr a]
    norm_num
  rw [if_neg a,weight]
  rw [←cardFactors_eq_one_iff_prime] at a
  have u : (2:ℝ) ≤ cardFactors (p+2) := by exact_mod_cast (show 2 ≤ cardFactors (p+2) by omega)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (pow_nonneg hr _)

theorem sound {r : ℝ} (hr : 0 ≤ r) (X : ℕ) : score r X ≤ ((twins X).card:ℝ) := by
  rw [score,Tail.total,twins,←sum_boole]
  apply sum_le_sum
  intro p _
  exact minorant hr p

theorem enough {r : ℕ → ℝ} (h : ∀ x, 0 ≤ r x)
    (u : ∀ N : ℕ, ∃ X ≥ N, first (r X) X < 2 * mass (r X) X) :
    GapTwo.Shared.Goal := by
  intro N
  obtain ⟨X,b,g⟩ := u N
  have t := sound (h X) X
  rw [tilt] at t
  have p : 0 < (twins X).card := by exact_mod_cast (lt_of_lt_of_le (sub_pos.mpr g) t)
  obtain ⟨x,s⟩ := card_pos.mp p
  obtain ⟨j,k⟩ := mem_filter.mp s
  obtain ⟨i,v⟩ := mem_filter.mp j
  exact ⟨x,b.trans_lt (mem_Ioc.mp i).1,v,k⟩

#print axioms tilt
#print axioms sound
#print axioms enough
end
end GapTwo.Soft
