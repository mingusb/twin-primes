import DriftFinite

namespace GapTwo.Drift
open Strip Strip.Survivor Finset Filter Real Classical Tail
noncomputable section
variable {P S : Finset ℕ} {X j q : ℕ}

theorem expand (h : Good P) (X j : ℕ) :
    (∑ p ∈ primes X, sym j P (fun q => if q ∣ p+2 then 1 else 0)) =
    sym j P Barrier.g * (primes X).card + rem X j P := by
  simp_rw [fun p : ℕ => indicator h (by omega : 0 < p+2) j]
  rw [sum_comm, sym, sum_mul, rem, ←sum_add_distrib]
  refine sum_congr rfl ?_
  intro S m
  have hs := h.sub (mem_powersetCard.mp m).1
  have z := (arithmetic (s:=S) (fun _ a => (hs _ a).2)).2
  have b : mean X (modulus S) = (∏ q ∈ S, Barrier.g q) * (primes X).card := by
    rw [mean,z,Nat.cast_prod,←prod_inv_distrib]
    congr 1
    refine prod_congr rfl ?_
    intro q hq
    rw [Barrier.g,Nat.cast_sub (hs q hq).2.one_le,Nat.cast_one]
  rw [remainder,b,add_sub_cancel]
  rfl

theorem first (h : Good P) (X : ℕ) :
    (∑ p ∈ primes X, hits P (p+2)) = center P * (primes X).card + rem X 1 P := by
  simpa only [sym_one,raw,center] using expand h X 1

theorem second (h : Good P) (X : ℕ) :
    (∑ p ∈ primes X, (hits P (p+2))^2) - (∑ p ∈ primes X, hits P (p+2)) =
    ((center P)^2 - ∑ q ∈ P, (Barrier.g q)^2) * (primes X).card + 2 * rem X 2 P := by
  have t := congrArg (fun z : ℝ => 2*z) (expand h X 2)
  rw [mul_add,←mul_assoc,Finset.mul_sum,sym_two] at t
  rw [center,←sum_sub_distrib,← t]
  refine sum_congr rfl ?_
  intro p _
  rw [sym_two,raw]
  congr 1
  simp [hits,hit,ite_pow]

theorem variance (h : Good P) (X : ℕ) :
    deviation X P = (center P - ∑ q ∈ P, (Barrier.g q)^2) * (primes X).card +
      (1 - 2 * center P) * rem X 1 P + 2 * rem X 2 P := by
  have t := second h X
  rw [first h] at t
  unfold deviation
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,
    ←Finset.mul_sum,first h X]
  linarith only [t]

#print axioms variance
end
end GapTwo.Drift
