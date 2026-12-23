module
public import MirrorMass

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def rate (P : Finset ℕ) (q : ℕ) : ℝ := if q ∈ P then Barrier.g q else (q:ℝ)⁻¹
def weight (P : Finset ℕ) (n : ℕ) := n.factorization.prod fun p r => rate P p ^ r
def part (P : Finset ℕ) (D : ℕ) := ∑ k ∈ odds D, weight P k
def changeAt (P : Finset ℕ) (q D : ℕ) := part (insert q P) D - part P D

variable {P Q : Finset ℕ} {D q k : ℕ}

theorem rate_pos (P : Finset ℕ) {r : ℕ} (p : Nat.Prime r) : 0 ≤ rate P r := by
  rw [rate]
  split
  · exact inv_nonneg.mpr (sub_nonneg.mpr (Nat.one_le_cast.mpr p.pos))
  · positivity

theorem weight_pos (P : Finset ℕ) (k : ℕ) : 0 ≤ weight P k := by
  rw [weight,Finsupp.prod,Nat.support_factorization]
  exact prod_nonneg fun _ m => pow_nonneg (rate_pos P (Nat.prime_of_mem_primeFactors m)) _

theorem by_prime (P : Finset ℕ) (p : q.Prime) (v : 0 < k) :
    weight P (q*k) = rate P q * weight P k := by
  rw [weight,Nat.factorization_mul p.ne_zero v.ne',p.factorization,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun p r => rate P p ^ r) (pow_zero _),pow_one]
  rfl

theorem monotone (s : P ⊆ Q) (k : ℕ) : weight P k ≤ weight Q k := by
  rw [weight,weight,Finsupp.prod,Finsupp.prod,Nat.support_factorization]
  apply Finset.prod_le_prod₀ (fun _ m => pow_nonneg (rate_pos P (Nat.prime_of_mem_primeFactors m)) _)
  intro p m
  have a := Nat.prime_of_mem_primeFactors m
  apply pow_le_pow_left₀ (rate_pos P a)
  by_cases b : p ∈ P
  · simp [rate,b,s b]
  by_cases c : p ∈ Q
  · have j : (1:ℝ) < p := Nat.one_lt_cast.mpr a.one_lt
    rw [rate,rate,if_neg b,if_pos c,Barrier.g]
    exact inv_anti₀ (by linarith : 0 < (p:ℝ)-1) (by linarith)
  · simp [rate,b,c]

theorem empty_weight (v : 0 < k) : weight ∅ k = (k:ℝ)⁻¹ := by
  have a := congrArg (fun n : ℕ => (n:ℝ)⁻¹) (Nat.prod_factorization_pow_eq_self v.ne')
  simp only [weight,Finsupp.prod,rate,notMem_empty,if_false,inv_pow,Nat.cast_prod,
    Nat.cast_pow,prod_inv_distrib] at a ⊢
  exact a

theorem end_eq (D : ℕ) : part (Barrier.head D) D = total D := by
  apply sum_congr rfl
  intro k m
  obtain ⟨u,b,o⟩ := odds_iff.mp m
  apply Finsupp.prod_congr
  intro p i
  rw [Nat.support_factorization] at i
  obtain ⟨pr,v,_⟩ := Nat.mem_primeFactors.mp i
  have a : p ≠ 2 := by rintro rfl; exact o.not_two_dvd_nat v
  have j := pr.two_le
  rw [rate,if_pos ((Barrier.head_iff (Nat.cast_nonneg D)).mpr
    ⟨by omega,Nat.cast_le.mpr ((Nat.le_of_dvd u v).trans b),pr⟩)]


#print axioms monotone
end
end GapTwo.Mirror
