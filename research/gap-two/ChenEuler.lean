import ChenModel

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
noncomputable section

variable {P : Finset ℕ} {Q q : ℕ}

/-- Cost of marking Q. Repeated prime factors appear in the denominator Q
but a local sieve factor is removed only once. -/
def price (Q : ℕ) : ℝ := 1 / (Q * Barrier.V Q.primeFactors)

theorem cost_pos (h : Tail.Good P) : 0 < Barrier.V P :=
  prod_pos (fun q m => sub_pos.mpr (Cof.g_lt (h q m).1))

theorem price_ge (h : Tail.Good Q.primeFactors) (u : 0 < Q) :
    1 / (Q:ℝ) ≤ price Q := by
  have b : Barrier.V Q.primeFactors ≤ 1 :=
    prod_le_one (fun q m => sub_nonneg.mpr (Cof.g_lt (h q m).1).le)
      (fun q m => sub_le_self _ (Barrier.g_pos (h q m).1).1)
  exact div_le_div_of_nonneg_left zero_le_one
    (mul_pos (Nat.cast_pos.mpr u) (cost_pos h)) (mul_le_of_le_one_right (Nat.cast_nonneg _) b)

theorem product_eq (h : Tail.Good P) (Q : ℕ) :
    sieveProductPrimeFactors (model Q h) = ∏ p ∈ P, (1-Cof.unit Q p) := by
  rw [sieveProductPrimeFactors,active]
  exact prod_congr rfl fun p m => congrArg (fun x : ℝ => 1-x) (Cof.nu_eq Q (h p m).2)

theorem euler (h : Tail.Good P) (u : 0 < Q) (sub : Q.primeFactors ⊆ P) :
    sieveProductPrimeFactors (model Q h) / Q.totient = Barrier.V P * price Q := by
  have ft : (Q.totient:ℝ) = Q * ∏ p ∈ Q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have e := congrArg (fun v : ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors Q)
    push_cast at e
    exact e
  have k : (∏ p ∈ Q.primeFactors, (1 - Cof.unit Q p)) = (Q.totient:ℝ) / Q := by
    rw [ft,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr u.ne' : (Q:ℝ) ≠ 0)]
    exact prod_congr rfl fun p m => by rw [Cof.unit,if_pos (Nat.mem_primeFactors.mp m).2.1]
  have j : (∏ p ∈ P \ Q.primeFactors, (1 - Cof.unit Q p)) = Barrier.V (P \ Q.primeFactors) := by
    apply prod_congr rfl
    intro p m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    rw [Cof.unit,if_neg (fun d => b (Nat.mem_primeFactors.mpr ⟨(h p a).2,d,u.ne'⟩))]
  have e : Barrier.V P = Barrier.V (P \ Q.primeFactors) * Barrier.V Q.primeFactors :=
    (prod_sdiff sub).symm
  have cp := cost_pos (h.sub sub)
  have pos := Nat.totient_pos.mpr u
  rw [product_eq,←prod_sdiff sub,k,j,e,price]
  field_simp

theorem euler_extra (h : Tail.Good P) (u : 0 < Q) (sub : Q.primeFactors ⊆ P)
    (a : q.Prime) (b : q ∉ P) :
    sieveProductPrimeFactors (model (Q*q) h) / (Q*q).totient =
      Barrier.V P * price Q / (q-1:ℝ) := by
  have n : ¬ q ∣ Q := fun d => b (sub (Nat.mem_primeFactors.mpr ⟨a,d,u.ne'⟩))
  have e : sieveProductPrimeFactors (model (Q*q) h) = sieveProductPrimeFactors (model Q h) := by
    rw [product_eq,product_eq]
    refine prod_congr rfl ?_
    intro p m
    have v := (h p m).2
    have t : ¬p ∣ q := fun d => b (by rwa [←(Nat.prime_dvd_prime_iff_eq v a).mp d])
    simp [Cof.unit,v.dvd_mul,t]
  rw [e,←euler h u sub,Nat.totient_mul (a.coprime_iff_not_dvd.mpr n).symm,
      Nat.totient_prime a,Nat.cast_mul,Nat.cast_sub a.one_le,Nat.cast_one,div_mul_eq_div_div]

#print axioms price_ge
#print axioms euler
#print axioms euler_extra
end
end GapTwo.Chen
