import CountBoundary

/-! How much can the average log size of a least factor certify?
No distribution assumptions or limits enter the lower bound. -/
namespace ShiftTest
open Classical Finset Real
noncomputable section

def exponent (n : ℕ) : ℝ := log n.minFac / log n
def survivors (X : ℕ) := (primes X).filter (passes X)
def mass (X : ℕ) : ℝ := ∑ p ∈ survivors X, exponent (p+2)
def meanFactor (X : ℕ) : ℝ := mass X / H X

theorem prime_value {n : ℕ} (h : n.Prime) : exponent n = 1 := by
  have t : 0 < log n := log_pos (by exact_mod_cast h.one_lt)
  rw [exponent,h.minFac_eq,div_self t.ne']

theorem composite_value {n : ℕ} (v : 1 < n) (h : ¬ n.Prime) :
    2 * exponent n ≤ 1 := by
  have l : 0 < log n := log_pos (by exact_mod_cast v)
  have j : (n.minFac:ℝ)^2 ≤ n := by
    exact_mod_cast Nat.minFac_sq_le_self (by omega) h
  have w := log_le_log (by have := Nat.minFac_pos n; positivity) j
  rw [log_pow] at w
  rw [exponent, ← mul_div_assoc,div_le_iff₀ l]
  norm_num at w ⊢
  exact w

theorem surviving_twins (X : ℕ) :
    ((survivors X).filter fun p => (p+2).Prime) = (band X).filter Twins := by
  ext p
  simp only [survivors,primes,mem_filter,Twins]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.1,h.2.1⟩,includes (inside.mp h.1).1 h.2.2⟩,h.2.2⟩⟩

theorem mass_bound (X : ℕ) : 2 * mass X ≤ (H X:ℝ) + T X := by
  have l (p : ℕ) (_ : p ∈ survivors X) :
      2 * exponent (p+2) ≤ 1 + if (p+2).Prime then (1:ℝ) else 0 := by
    split
    · rename_i h
      rw [prime_value h]
      norm_num
    · rename_i h
      rw [add_zero]
      exact composite_value (by omega) h
  have b := sum_le_sum l
  rw [← mul_sum,sum_add_distrib,sum_boole,surviving_twins] at b
  rw [sum_const,nsmul_eq_mul,mul_one] at b
  exact b

theorem certificate {X : ℕ} (h : 0 < H X) :
    (2 * meanFactor X - 1) * H X ≤ (T X:ℝ) := by
  have u : 0 < (H X:ℝ) := by exact_mod_cast h
  rw [meanFactor,sub_mul,mul_assoc,div_mul_cancel₀ _ u.ne',one_mul]
  linarith only [mass_bound X]

theorem mean_suffices (h : ∀ b : ℕ, ∃ X > b, 1/2 < meanFactor X) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro b
  obtain ⟨X,v,k⟩ := h b
  have a : 0 < H X := by
    by_contra! d
    rw [meanFactor,show H X = 0 by omega] at k
    norm_num at k
  have t : (0:ℝ) < T X :=
    lt_of_lt_of_le (mul_pos (by linarith) (by exact_mod_cast a)) (certificate a)
  exact ⟨X,v,(exact_sign X).mpr (by exact_mod_cast t)⟩

/-- A lower certificate using only integer powers. -/
theorem power_certificate {X K : ℕ} (a : ℕ → ℕ)
    (verified : ∀ p ∈ survivors X, (p+2) ^ a p ≤ (p+2).minFac ^ K) :
    2 * (∑ p ∈ survivors X, a p) ≤ K * (H X + T X) := by
  have l (p : ℕ) (hp : p ∈ survivors X) :
      2 * a p ≤ K + if (p+2).Prime then K else 0 := by
    have j := verified p hp
    have v : 1 < p+2 := by omega
    split
    · rename_i h
      rw [h.minFac_eq] at j
      have : a p ≤ K := by
        by_contra! e
        exact (Nat.pow_lt_pow_right v e).not_ge j
      omega
    · rename_i h
      have t : (p+2)^(2*a p) ≤ (p+2)^K := by
        rw [Nat.mul_comm 2,pow_mul]
        apply (Nat.pow_le_pow_left j 2).trans
        rw [← pow_mul,Nat.mul_comm K,pow_mul]
        exact Nat.pow_le_pow_left (Nat.minFac_sq_le_self (by omega) h) K
      by_contra! u
      exact (Nat.pow_lt_pow_right v (by omega : K < 2 * a p)).not_ge t
  have w := sum_le_sum l
  rw [← mul_sum,sum_add_distrib,← sum_filter,surviving_twins,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at w
  rw [mul_add,Nat.mul_comm K (H X),Nat.mul_comm K (T X)]
  exact w

#print axioms power_certificate
#print axioms prime_value
#print axioms composite_value
#print axioms mass_bound
#print axioms certificate
#print axioms mean_suffices
end
end ShiftTest
