import ShiftTest

/-! Each summand uses a disjoint interval (2^j,2^(j+1)].
The accumulation starts at j = 1 so log X is positive. -/
namespace ShiftTest
open Finset
noncomputable section

def normalized (M : ℕ → ℝ) (i : ℕ) : ℝ :=
  27 * sum (2^(i+1)) / M (2^(i+1))

def running (M : ℕ → ℝ) (J : ℕ) := ∑ i ∈ range J, normalized M i

/-- Finitely many exceptional intervals incur a single fixed additive cost. -/
theorem prefixBound {M : ℕ → ℝ} (h : Inputs M)
    (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ b : ℕ, ∀ J ≥ b, running M b + 0.277 * ((J:ℝ) - b) ≤ running M J := by
  obtain ⟨b,v⟩ := positiveTail h last
  refine ⟨b,?_⟩
  intro J u
  induction J, u using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have w : b ≤ 2^(j+1) := by
      have a := Nat.lt_two_pow_self (n:=j+1)
      omega
    obtain ⟨p,e⟩ := v _ w
    have a : (0.277:ℝ) < normalized M j := (lt_div_iff₀ p).mpr e
    have step : running M (j+1) = running M j + normalized M j := sum_range_succ _ _
    rw [step, Nat.cast_succ]
    linarith only [ih,a]

/-- The sole extra input is upper control of a mean along arbitrarily long
prefixes. No particular interval or eventual pointwise sign is prescribed. -/
theorem fromMean {M : ℕ → ℝ} (h : Inputs M) {t : ℝ} (gap : t < 0.277)
    (mean : ∀ n : ℕ, ∃ J ≥ n, running M J ≤ t * J) :
    PaperLib.Nat.TwinPrimeConjecture := by
  by_contra last
  obtain ⟨b,w⟩ := prefixBound h last
  obtain ⟨n,u⟩ := exists_nat_gt ((0.277 * b - running M b)/(0.277-t))
  obtain ⟨J,k,v⟩ := mean (max b n)
  have s : (n:ℝ) ≤ J := by exact_mod_cast ((le_max_right b n).trans k)
  have a := (div_lt_iff₀ (by linarith : 0 < 0.277-t)).mp (u.trans_le s)
  linarith only [a,v,w J ((le_max_left b n).trans k)]

/-- Conversely, a controlled mean forces a good individual block arbitrarily
far out. The averaging criterion does not follow from a lone good block. -/
theorem blockFromMean {M : ℕ → ℝ} {t : ℝ} (gap : t < 0.277)
    (mean : ∀ n : ℕ, ∃ J ≥ n, running M J ≤ t * J) :
    ∀ b : ℕ, ∃ j ≥ b, normalized M j < 0.277 := by
  intro b
  by_contra! high
  obtain ⟨n,u⟩ := exists_nat_gt ((0.277 * b - running M b)/(0.277-t))
  obtain ⟨J,k,v⟩ := mean (max b n)
  have s : (n:ℝ) ≤ J := by exact_mod_cast ((le_max_right b n).trans k)
  have a := (div_lt_iff₀ (by linarith : 0 < 0.277-t)).mp (u.trans_le s)
  have step : ∀ m ≥ b, running M b + 0.277 * ((m:ℝ)-b) ≤ running M m := by
    intro m w
    induction m, w using Nat.le_induction with
    | base => simp
    | succ j v ih =>
      rw [show running M (j+1) = running M j + normalized M j from sum_range_succ _ _,
        Nat.cast_succ]
      linarith only [ih,high j v]
  linarith only [a,v,step J ((le_max_left b n).trans k)]

#print axioms prefixBound
#print axioms fromMean
#print axioms blockFromMean
end
end ShiftTest
