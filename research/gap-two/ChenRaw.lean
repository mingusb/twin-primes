import ChenEuler

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
noncomputable section

variable {P : Finset ℕ} {Q X d D : ℕ}

def rows (X Q : ℕ) (P : Finset ℕ) :=
  (primes X).filter fun p => Q ∣ p+2 ∧ (modulus P).Coprime ((p+2)/Q)

def raw (X Q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ d ∈ (modulus P).divisors, w d * classSize X (Q*d)

theorem sliced (X : ℕ) (u : 0 < Q) (h : Tail.Good P) (w : ℕ → ℝ) :
    raw X Q P w = ∑ p ∈ (primes X).filter (fun p => Q ∣ p+2),
      ∑ d ∈ ((modulus P).gcd ((p+2)/Q)).divisors, w d := by
  simp only [raw,classSize,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases g : Q ∣ p+2
  · have v (d : ℕ) : Q*d ∣ p+2 ↔ d ∣ (p+2)/Q := by
      conv_rhs => rw [←Nat.mul_dvd_mul_iff_left u,Nat.mul_div_cancel' g]
    rw [if_pos g,←Nat.divisors_filter_dvd_of_dvd (Tail.positive h).ne' (Nat.gcd_dvd_left _ _)]
    simp only [v,sum_filter,Nat.dvd_gcd_iff]
    exact sum_congr rfl fun d m => by simp [(Nat.mem_divisors.mp m).1]
  have z (d : ℕ) : ¬Q*d ∣ p+2 := fun m => g ((dvd_mul_right _ _).trans m)
  simp [z,g]

theorem simple (X Q : ℕ) (P : Finset ℕ) :
    ((rows X Q P).card:ℝ) =
      ∑ p ∈ (primes X).filter (fun p => Q ∣ p+2),
         if (modulus P).gcd ((p+2)/Q) = 1 then 1 else 0 := by
  simp only [rows,sum_boole,filter_filter,Nat.coprime_iff_gcd_eq_one]

theorem squarefree (h : Tail.Good P) : Squarefree (modulus P) :=
  (arithmetic (s:=P) (fun _ m => (h _ m).2)).1

theorem lower (X : ℕ) (u : 0 < Q) (h : Tail.Good P) (l : ∀ p ∈ P, p < D) :
    raw X Q P (lowerRosserWeight (modulus P) D) ≤ ((rows X Q P).card:ℝ) := by
  rw [sliced X u h,simple]
  have w := lowerRosserWeight_certificate (D:=D) (squarefree h) (Tail.positive h).ne'
    (by rwa [Tail.factors h])
  exact sum_le_sum fun p _ => lowerRosserWeight_divisor_sum w (Nat.gcd_dvd_left _ _)

theorem upper (X : ℕ) (u : 0 < Q) (h : Tail.Good P) (a : 1 < D) (l : ∀ p ∈ P, p < D) :
    ((rows X Q P).card:ℝ) ≤ raw X Q P (upperRosserWeight (modulus P) D) := by
  rw [sliced X u h,simple]
  have w := upperRosserWeight_certificate (D:=D) (squarefree h) (Tail.positive h).ne'
    a (by rwa [Tail.factors h])
  exact sum_le_sum fun p _ => upperRosserWeight_divisor_sum w (Nat.gcd_dvd_left _ _)

theorem centered (h : Tail.Good P) (Q : ℕ) (dv : d ∣ modulus P) :
    (↑(Q*d).totient:ℝ)⁻¹ = (model Q h).nu d * (Q.totient:ℝ)⁻¹ := by
  have g := h.sub ((Nat.primeFactors_mono dv (Tail.positive h).ne').trans_eq (Tail.factors h))
  have t := Cof.center Q g
  have z := Nat.prod_primeFactors_of_squarefree ((squarefree h).squarefree_of_dvd dv)
  rw [modulus,z] at t
  change _ = Cof.nu Q d * _
  rwa [Cof.nu,ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_dvd_of_pos dv (Tail.positive h)).ne']

def noise (X Q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ d ∈ (modulus P).divisors, w d * remainder X (Q*d)

theorem expansion (h : Tail.Good P) (Q X : ℕ) (w : ℕ → ℝ) :
    raw X Q P w = (model Q h).mainSum w * (primes X).card / Q.totient + noise X Q P w := by
  rw [raw,BoundingSieve.mainSum,noise,sum_mul,sum_div,show (model Q h).prodPrimes = modulus P by rfl,←sum_add_distrib]
  apply sum_congr rfl
  intro d m
  rw [remainder,mean,centered h Q (Nat.mem_divisors.mp m).1,div_eq_mul_inv]
  ring

#print axioms lower
#print axioms upper
#print axioms expansion
end
end GapTwo.Chen
