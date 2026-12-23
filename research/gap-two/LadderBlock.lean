import LadderMass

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

variable {P S F A : Finset ℕ} {D X d : ℕ}

theorem parts (s : S ⊆ P) :
    modulus (P \ S) * modulus S = modulus P ∧ V (P \ S) * V S = V P :=
  ⟨prod_sdiff s,prod_sdiff s⟩

theorem remove (s : S ⊆ P) (X d : ℕ) :
    census P X d = ∑ p ∈ admitted (modulus S) X,
      (if d ∣ p+2 then (1:ℝ) else 0) * (if (p+2).Coprime (modulus (P \ S)) then 1 else 0) := by
  rw [census,admitted,admitted,sum_filter,sum_filter,←(parts s).1]
  refine sum_congr rfl fun p _ => ?_
  simp only [Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all only [mul_one,mul_zero] <;> grind

theorem cross (c : d.Coprime (modulus F)) (a : A ⊆ (modulus F).divisors)
    (S : Finset ℕ) (X : ℕ) (u : ℕ → ℝ) :
    ∑ p ∈ admitted (modulus S) X, (if d ∣ p+2 then (1:ℝ) else 0) * mask A u (p+2)
      = ∑ f ∈ A, u f * census S X (d*f) := by
  simp only [mask,census,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f i => sum_congr rfl fun p _ => ?_
  have v := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (a i)).1 c
  have e : d*f ∣ p+2 ↔ d ∣ p+2 ∧ f ∣ p+2 :=
    ⟨fun y => ⟨(dvd_mul_right _ _).trans y,(dvd_mul_left _ _).trans y⟩,
      fun h => v.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases l : d ∣ p+2 <;> by_cases r : f ∣ p+2 <;> simp [e,l,r]

#print axioms parts
#print axioms remove
#print axioms cross
end
end GapTwo.Ladder
