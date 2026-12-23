module
public import MissFraction

@[expose] public section


/-! Ordered choices of small odd primes. Repeated choices are allowed.
The same divisibility-fibre estimate will be used on the two sides
of the sieve, for candidate partners and for error moduli. -/
namespace GapTwo.Moving
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def tuples (P : Finset ℕ) (k : ℕ) := Fintype.piFinset fun _ : Fin k => P
def joint {k : ℕ} (v : Fin k → ℕ) := ∏ i, v i

variable {k n : ℕ} {P : Finset ℕ} {v : Fin k → ℕ}

theorem mass (P : Finset ℕ) (k : ℕ) :
    ∑ v ∈ tuples P k, 1 / (joint v:ℝ) = (∑ q ∈ P, 1 / (q:ℝ))^k := by
  rw [Finset.sum_pow']
  simp only [tuples,joint,Nat.cast_prod,one_div,prod_inv_distrib]

theorem product (a : Tail.Good P) (b : v ∈ tuples P k) :
    0 < joint v ∧ Odd (joint v) ∧ cardFactors (joint v) = k := by
  have aux (s : Finset (Fin k)) : 0 < ∏ i ∈ s, v i ∧ Odd (∏ i ∈ s, v i) ∧
      cardFactors (∏ i ∈ s, v i) = s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      obtain ⟨d,p⟩ := a _ (Fintype.mem_piFinset.mp b i)
      rw [prod_insert h,card_insert_of_notMem h]
      exact ⟨Nat.mul_pos p.pos ih.1,(p.odd_of_ne_two (by omega)).mul ih.2.1,by
        rw [cardFactors_mul p.ne_zero ih.1.ne',cardFactors_apply_prime p,ih.2.2,add_comm]⟩
  simpa [joint] using aux univ

theorem multiplicity (a : Tail.Good P) (k : ℕ) (hn : n ≠ 0) :
    ((tuples P k).filter (fun v => joint v ∣ n)).card ≤ n.primeFactors.card^k := by
  rw [←Fintype.card_piFinset_const]
  apply card_le_card
  intro v m
  obtain ⟨b,l⟩ := mem_filter.mp m
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Nat.mem_primeFactors.mpr ⟨(a _ (Fintype.mem_piFinset.mp b i)).2,
    (dvd_prod_of_mem v (mem_univ i)).trans l, hn⟩

theorem forgotten (n : ℕ) : n.primeFactors.card ≤ cardFactors n := by
  rw [←Nat.toFinset_factors]
  exact List.toFinset_card_le _

theorem bits {X : ℕ} (hn : 0 < n) (h : n ≤ X) :
    (n.primeFactors.card:ℝ) ≤ log X / log 2 := by
  have m : 2^n.primeFactors.card ≤ n := calc
    _ = ∏ _ ∈ n.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ q ∈ n.primeFactors, q := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun _ a => (Nat.mem_primeFactors.mp a).1.two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),←Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast m.trans h)

#print axioms mass
#print axioms product
#print axioms multiplicity
#print axioms bits
end
end GapTwo.Moving
