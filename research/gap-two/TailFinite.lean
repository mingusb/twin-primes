import Strip.SurvivorMain
import Strip.SurvivorAP

/-! Discount an observation by a factor of two for each distinct
small prime that divides the neighbor. The full count Ω is only
used in the lower comparison on rows with few factors. -/
namespace GapTwo.Tail
open Strip Strip.Survivor Finset Classical Filter
open ArithmeticFunction hiding log
noncomputable section

def Good (P : Finset ℕ) : Prop := ∀ q ∈ P, 3 ≤ q ∧ q.Prime
def hit (P : Finset ℕ) (n : ℕ) := P.filter fun q => q ∣ n
def discount (P : Finset ℕ) (n : ℕ) := (1/2:ℝ)^(hit P n).card
def scaleDown (P : Finset ℕ) := ∏ q ∈ P, (1 - Barrier.g q / 2)
def few (X k : ℕ) := (primes X).filter fun p => cardFactors (p+2) ≤ k
def coeff (S : Finset ℕ) := (-(1/2):ℝ)^S.card

variable {P S : Finset ℕ} {X k n : ℕ}

theorem Good.sub (h : Good P) (s : S ⊆ P) : Good S :=
  fun q m => h q (s m)

theorem hit_le (h : Good P) (v : 0 < n) : (hit P n).card ≤ cardFactors n := by
  have a : hit P n ⊆ n.primeFactors := by
    intro q m
    obtain ⟨p,e⟩ := mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(h _ p).2,e,v.ne'⟩
  rw [←Nat.toFinset_factors] at a
  exact (card_le_card a).trans (List.toFinset_card_le _)

theorem discount_lower (h : Good P) (X k : ℕ) :
    ((few X k).card:ℝ) * (1/2:ℝ)^k ≤ ∑ p ∈ primes X, discount P (p+2) := by
  rw [←nsmul_eq_mul,←sum_const]
  apply (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold discount;positivity))
  intro p hp
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    ((hit_le h (by omega : 0 < p+2)).trans (mem_filter.mp hp).2)

theorem sub_iff (h : Good P) (s : S ⊆ P) (v : 0 < n) :
    S ⊆ hit P n ↔ modulus S ∣ n := by
  constructor
  · intro u
    have e : S ⊆ n.primeFactors := by
      intro q m
      exact Nat.mem_primeFactors.mpr ⟨(h _ (s m)).2,(mem_filter.mp (u m)).2,v.ne'⟩
    exact (prod_dvd_prod_of_subset S n.primeFactors id e).trans (Nat.prod_primeFactors_dvd n)
  intro dv q hq
  exact mem_filter.mpr ⟨s hq,(dvd_prod_of_mem id hq).trans dv⟩

theorem discount_expansion (h : Good P) (v : 0 < n) :
    discount P n = ∑ S ∈ P.powerset, coeff S * (if modulus S ∣ n then (1:ℝ) else 0) := by
  have b : P.powerset.filter (fun S => modulus S ∣ n) = (hit P n).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun ⟨s,t⟩ => (sub_iff h s v).mpr t, fun a =>
      let k := a.trans (filter_subset _ _)
      ⟨k,(sub_iff h k v).mp a⟩⟩
  simp only [mul_ite,mul_one,mul_zero,←sum_filter,b]
  have a := prod_one_add (f:=fun _ : ℕ => -(1/2:ℝ)) (hit P n)
  simpa only [discount,coeff,prod_const,show (1:ℝ)+-(1/2)=1/2 by norm_num] using a

theorem mean_expansion (h : Good P) (X : ℕ) :
    scaleDown P * (primes X).card = ∑ S ∈ P.powerset, coeff S * mean X (modulus S) := by
  have v : scaleDown P = ∏ q ∈ P, (1 + (-(1/2:ℝ))*Barrier.g q) := by
    apply prod_congr rfl
    intro q _
    ring
  rw [v,prod_one_add,sum_mul]
  apply sum_congr rfl
  intro S m
  have hs := h.sub (mem_powerset.mp m)
  have z := (arithmetic (s:=S) (fun _ a => (hs _ a).2)).2
  rw [mean,z,prod_mul_distrib,prod_const,coeff,Nat.cast_prod,←prod_inv_distrib,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro q hq
  rw [Barrier.g,Nat.cast_sub (hs q hq).2.one_le,Nat.cast_one]

theorem identity (h : Good P) (X : ℕ) :
    (∑ p ∈ primes X, discount P (p+2)) = scaleDown P * (primes X).card +
      ∑ S ∈ P.powerset, coeff S * remainder X (modulus S) := by
  simp_rw [fun p : ℕ => discount_expansion h (by omega : 0 < p+2)]
  rw [sum_comm,mean_expansion h,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [←mul_sum,←mul_add,remainder,add_sub_cancel,classSize]

#print axioms discount_lower
#print axioms identity
end
end GapTwo.Tail
