module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowPrimePrefix

@[expose] public section


/-! The nonprincipal carrier required by the first line of Pan (2.4), and the
literal bad-prime correction used in (2.12).  The existing `panIymLow` is not
changed and is not asserted to be small. -/
namespace AnalyticNumberTheory.LargeSieve.PanLow
open Classical Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Puncture the principal character before applying SW. -/
def nonprincipalPrimitiveCharacters (q : ℕ) : Finset (PrimitiveCharacter q) :=
  univ.filter (fun χ => χ.1 ≠ 1)


@[simp] theorem nonprincipalPrimitiveCharacters_one : nonprincipalPrimitiveCharacters 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro χ hχ
  have he : χ.1 = 1 := by
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x
    simp
  exact (mem_filter.mp hχ).2 he

theorem nonprincipalPrimitiveCharacters_eq_univ {q : ℕ} (hq : 2 ≤ q) :
    nonprincipalPrimitiveCharacters q = univ := by
  ext χ
  simp only [nonprincipalPrimitiveCharacters, mem_filter, mem_univ, true_and]
  exact iff_true_intro (primitiveCharacter_ne_one_of_two_le hq χ)


/-- The actual prime prefix with the restriction (n,m)=1. -/
def coprimePrimePrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y m : ℕ) : ℂ :=
  ∑ n ∈ range (y + 1), if n.Prime ∧ n.Coprime m then χ (n : ZMod q) else 0

/-- Exactly the discarded primes dividing m, not a von Mangoldt surrogate. -/
theorem primePrefix_sub_coprimePrimePrefix {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) :
    primePrefix χ y - coprimePrimePrefix χ y m =
      ∑ n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m),
        χ (n : ZMod q) := by
  simp only [primePrefix, coprimePrimePrefix, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · rw [if_pos hp]
    by_cases hc : n.Coprime m
    · rw [if_pos ⟨hp, hc⟩, if_neg (by tauto : ¬ (n.Prime ∧ ¬ n.Coprime m))]
      exact sub_self _
    · rw [if_neg (by tauto : ¬ (n.Prime ∧ n.Coprime m)), if_pos ⟨hp, hc⟩, sub_zero]
  · rw [if_neg hp, if_neg (by tauto : ¬ (n.Prime ∧ n.Coprime m)),
      if_neg (by tauto : ¬ (n.Prime ∧ ¬ n.Coprime m)), sub_self]

/-- Uniform bad-prime bound by omega(m).  The positive-m hypothesis is essential. -/
theorem norm_primePrefix_sub_coprimePrimePrefix_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) (hm : 0 < m) :
    ‖primePrefix χ y - coprimePrimePrefix χ y m‖ ≤ (m.primeFactors.card : ℝ) := by
  rw [primePrefix_sub_coprimePrimePrefix]
  calc
    _ ≤ ∑ n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m),
        ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m), (1 : ℝ) :=
      sum_le_sum fun n _ => χ.norm_le_one _
    _ ≤ (m.primeFactors.card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (show
        (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m) ⊆ m.primeFactors from by
          intro n hn
          rcases (mem_filter.mp hn).2 with ⟨hp, hc⟩
          exact Nat.mem_primeFactors.mpr ⟨hp, not_not.mp
            (by simpa only [hp.coprime_iff_not_dvd] using hc), hm.ne'⟩)


/-- The same actual prime indicator in the Icc normalization used by Pan. -/
theorem coprimePrimePrefix_eq_Icc {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) :
    coprimePrimePrefix χ y m =
      ∑ n ∈ Icc 1 y, (if n.Prime ∧ n.Coprime m then (1 : ℂ) else 0) *
        χ (n : ZMod q) := by
  have hr : range (y + 1) = insert 0 (Icc 1 y) := by
    exact (Nat.range_succ_eq_Icc_zero y).trans
      (by simpa using (insert_Icc_add_one_left_eq_Icc (Nat.zero_le y)).symm)
  unfold coprimePrimePrefix
  rw [hr, sum_insert (by simp)]
  simp only [Nat.not_prime_zero, false_and, ite_false, zero_add]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp


end
end AnalyticNumberTheory.LargeSieve.PanLow