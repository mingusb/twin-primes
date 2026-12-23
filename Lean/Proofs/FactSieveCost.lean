module
public import FactSieveFailure

@[expose] public section


/-! Counting large prime factors by a second order of summation eliminates
the sum over q without an estimate for the distribution of primes. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

lemma cost_identity (N y U : ℕ) :
    cost N y U = (∑ q ∈ candidates N y, N/q) + (candidates N y).card * (1 + U^12) := by
  simp only [cost,add_assoc,sum_add_distrib,sum_const,smul_eq_mul,mul_add]

theorem incidence (N : ℕ) (A : Finset ℕ) :
    (∑ q ∈ A, N/q) = ∑ n ∈ range N, (A.filter (· ∣ n+1)).card := by
  simp only [← Nat.card_multiples,card_filter]
  exact sum_comm

lemma divisors_below {k N y n : ℕ} (cut : N < (y+1)^(k+1)) (lo : 0 < n) (hi : n ≤ N) :
    ((candidates N y).filter (· ∣ n)).card ≤ k := by
  let B := (candidates N y).filter (· ∣ n)
  have sub : B ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨a,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp a).2.1,d,lo.ne'⟩
  have divides : (∏ p ∈ B, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans (Nat.prod_primeFactors_dvd n)
  have small : (y+1)^B.card ≤ N := calc
    _ = ∏ _p ∈ B, (y+1) := (prod_const _).symm
    _ ≤ ∏ p ∈ B, p := prod_le_prod (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2)
    _ ≤ N := (Nat.le_of_dvd lo divides).trans hi
  by_contra! t
  exact cut.not_ge ((Nat.pow_le_pow_right (by omega : 0 < y+1) t).trans small)

theorem small_cost {k N y U : ℕ} (cut : N < (y+1)^(k+1)) (room : (1+U^12)^2 ≤ N) :
    cost N y U ≤ N*(k+1) := by
  rw [cost_identity,incidence,Nat.mul_succ]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _n ∈ range N, k := sum_le_sum (fun n hn =>
        divisors_below cut (Nat.succ_pos n) (mem_range.mp hn))
      _ = N*k := by rw [sum_const,card_range,smul_eq_mul]
  have le : (candidates N y).card ≤ N.sqrt := by
    calc
      _ ≤ (Icc 1 N.sqrt).card := card_le_card (filter_subset ..)
      _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  rw [sq] at room
  exact (Nat.mul_le_mul le (Nat.le_sqrt.mpr room)).trans (Nat.sqrt_le N)

theorem rough_estimate {k X y U : ℕ} (hu : 1 ≤ U) (lim : U^2 ≤ X) (le : U ≤ y)
    (cut : 2*X+2 < (y+1)^(k+1)) (room : (1+U^12)^2 ≤ 2*X+2) :
    (composites X y).card * (H U / 2)^2 ≤ (↑(2*X+2:ℕ):ℝ) * ↑(k+1:ℕ) := by
  have pos : 0 ≤ H U := harmonic_nonneg _
  have hn : (H U / 2)^2 ≤ harmonic (odds U)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [odds_lower U]) _
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ((composites X y).card:ℝ))).trans ?_
  apply (size_only_cut hu lim le).trans
  exact_mod_cast small_cost cut room

#print axioms small_cost
#print axioms rough_estimate
end
end ShiftTest.Facts.Sieve
