module
public import CofactorModel

@[expose] public section


namespace GapTwo.Cof
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable section

def density (Q t : ℕ) (D : Finset ℕ → ℝ) :=
  ∑ s ∈ sets t D, sign s * ∏ q ∈ s, unit Q q

theorem center (Q : ℕ) {P : Finset ℕ} (h : Tail.Good P) :
    (↑(Q * modulus P).totient:ℝ)⁻¹ =
      (∏ q ∈ P, unit Q q) * (Q.totient:ℝ)⁻¹ := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q P u ih =>
    have pr := (h q (mem_insert_self _ _)).2
    have b := h.sub (subset_insert _ _)
    have n : ¬ q ∣ modulus P := by
      intro d
      have i := Nat.mem_primeFactors.mpr ⟨pr,d,(Tail.positive b).ne'⟩
      rw [Tail.factors b] at i
      exact u i
    have v : Q * modulus (insert q P) = q * (Q * modulus P) := by
      rw [modulus,prod_insert u,modulus]
      exact mul_left_comm _ _ _
    rw [v,prod_insert u,mul_assoc,←ih b]
    by_cases d : q ∣ Q
    · rw [Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left d _),Nat.cast_mul,
        mul_inv,unit,if_pos d]
    have k : ¬q ∣ Q * modulus P := fun l => (pr.dvd_mul.mp l).elim d n
    rw [Nat.totient_mul_of_prime_of_not_dvd pr k,Nat.cast_mul,Nat.cast_sub pr.one_le,
      Nat.cast_one,mul_inv,unit,if_neg d,Barrier.g]

theorem match_density (Q : ℕ) {t : ℕ} {a : ℝ} (x : 3^9 ≤ t) (l : 1/3 ≤ a) (u : a ≤ 5/8) :
    (model Q t).mainSum (lowerRosserWeight (model Q t).prodPrimes (height t a)) =
      density Q t (power t a) := by
  rw [mainSum_lowerRosserWeight_eq_setDensitySum,active,density,sets,sum_filter]
  apply sum_congr rfl
  intro s m
  have sub := mem_powerset.mp m
  rw [←match_weight x l u sub,Barrier.coef]
  have p : (∏ q ∈ s, (model Q t).nu q) = ∏ q ∈ s, unit Q q :=
    prod_congr rfl (fun q i => nu_eq Q (factor_prime (sub i)))
  rw [p,ite_mul,zero_mul]

theorem expected (Q X t : ℕ) (D : Finset ℕ → ℝ) :
    density Q t D * (primes X).card / Q.totient =
    ∑ s ∈ sets t D, sign s * mean X (Q * modulus s) := by
  rw [density,sum_mul,sum_div]
  apply sum_congr rfl
  intro s m
  have g : Tail.Good s := fun q h =>
    ⟨Barrier.lower3 (part m h),prime m h⟩
  rw [mean,center Q g]
  ring

#print axioms match_density
#print axioms expected
end
end GapTwo.Cof
