import Nested

/-! Use the precise Chen population in Green and Tao, Theorem 6.1,
doi:10.5802/jtnb.538. Their positive lower bound is an external input.
The inclusions and consequences below are proved here. -/
namespace Calculator.ChenBridge
open ShiftTest Finset ArithmeticFunction Filter
open Classical
noncomputable section

def chen (p : ℕ) : Prop :=
    (p+2).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q*r = p+2 ∧
      p^3 < q^11 ∧ p^3 < r^11

def rows (X : ℕ) := (primes X).filter chen
def G (X : ℕ) := (rows X).card

/-- The exponents differ by only 1/165. This explicit sufficient threshold
ensures the stricter filter at the upper endpoint still admits the row. -/
theorem cutoff {X p q : ℕ} (big : 2^44 ≤ X) (inside : X < p)
    (rough : p^3 < q^11) : (2*X+2)^4 < q^15 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : (11:ℕ) ≠ 0)).mp
  calc
    ((2*X+2)^4)^11 ≤ ((2*p)^4)^11 := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (by omega) _) _
    _ = 2^44 * p^44 := by rw [←pow_mul,mul_pow]
    _ ≤ p*p^44 := Nat.mul_le_mul_right _ (by omega)
    _ = (p^3)^15 := by rw [← pow_mul,← pow_succ']
    _ < (q^11)^15 := Nat.pow_lt_pow_left rough (by decide)
    _ = (q^15)^11 := by rw [←pow_mul,←pow_mul]

theorem fits (c : Nested.Cut) {X : ℕ}
    (transfer : ∀ p : ℕ, X < p → p^3 < (p+2).minFac^11 → Nested.keep c X p) :
    rows X ⊆ (Nested.rows c X).filter
      (fun p => cardFactors (p+2) ≠ 3) := by
  intro p hp
  obtain ⟨pr,m⟩ := mem_filter.mp hp
  have hi := (inside.mp (mem_filter.mp pr).1).1
  rcases m with prime|⟨q,r,pq,pr',prod,u,v⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨pr, Nested.keep_prime _ hi prime⟩,
      by rw [cardFactors_apply_prime prime]; decide⟩
  have low : p^3 < (p+2).minFac^11 := by
    rw [← prod]
    have t := Nat.minFac_prime (show q*r ≠ 1 by omega)
    rcases t.dvd_mul.mp (Nat.minFac_dvd (q*r)) with l|l
    · rw [(Nat.prime_dvd_prime_iff_eq t pq).mp l]
      exact u
    · rw [(Nat.prime_dvd_prime_iff_eq t pr').mp l]
      exact v
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨pr,transfer p hi low⟩,?_⟩
  rw [←prod,cardFactors_mul pq.ne_zero pr'.ne_zero,
      cardFactors_apply_prime pq,cardFactors_apply_prime pr']
  decide

theorem admitted {X : ℕ} (big : 2^44 ≤ X) :
    rows X ⊆ (Nested.rows Nested.marked X).filter
      (fun p => cardFactors (p+2) ≠ 3) :=
  fits _ fun _ hi low => cutoff big hi low

/-- The direct map to A works much earlier. Going via B would lose some
rows on finite test intervals. -/
theorem direct {X : ℕ} (big : 2^11 ≤ X) :
    rows X ⊆ (Nested.rows Nested.base X).filter
      (fun p => cardFactors (p+2) ≠ 3) := by
  apply fits
  intro p hi low
  simp only [Nested.keep,Nested.base,pow_one]
  apply (Nat.pow_lt_pow_iff_left (by decide : (11:ℕ) ≠ 0)).mp
  calc
    (2*X+2)^11 ≤ (2*p)^11 := Nat.pow_le_pow_left (by omega) _
    _ = 2^11*p^11 := mul_pow _ _ _
    _ ≤ p*p^11 := Nat.mul_le_mul_right _ (by omega)
    _ = (p^3)^4 := by rw [←pow_mul,←pow_succ']
    _ < ((p+2).minFac^11)^4 := Nat.pow_lt_pow_left low (by decide)
    _ = ((p+2).minFac^4)^11 := by rw [←pow_mul,←pow_mul]

theorem supply {X : ℕ} (big : 2^44 ≤ X) :
    G X ≤ Nested.pool Nested.marked X ∧
    Nested.pool Nested.marked X ≤ Nested.pool Nested.base X :=
  ⟨card_le_card (admitted big),Nested.pool_mono
    (by norm_num [Nested.before,Nested.base,Nested.marked]) _⟩

/-- The calculator compares close products directly to the independently
defined Chen population. No approximation or prime-count asymptotic. -/
theorem comparison {X : ℕ} (big : 2^11 ≤ X) {f : ℝ} (hf : f ≤ 1)
    (a : (Nested.far Nested.base X:ℝ) ≤ f * Nested.pool Nested.base X) :
    (1-f) * G X - nearCount X ≤ (T X:ℝ) := by
  have s : (G X:ℝ) ≤ Nested.pool Nested.base X := Nat.cast_le.mpr (card_le_card (direct big))
  have h : (T X:ℝ) + nearCount X + Nested.far Nested.base X = Nested.pool Nested.base X := by
    exact_mod_cast Nested.split_pool (by omega : 5 ≤ X) Nested.base
  linarith only [a,h,mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hf)]

theorem crossing {X : ℕ} (big : 2^11 ≤ X) {f n M : ℝ} (hf : f < 1)
    (a : (Nested.far Nested.base X:ℝ) ≤ f * Nested.pool Nested.base X)
    (b : (nearCount X:ℝ) ≤ n * M) (g : n / (1-f) * M < G X) : 0 < T X := by
  have l := sub_pos.mpr hf
  rw [div_mul_eq_mul_div,div_lt_iff₀ l] at g
  have t : (0:ℝ) < T X := by linarith only [comparison big hf.le a,b,g]
  exact_mod_cast t

/-- Compare the two kinds of products to different populations.
No constants from a lower-bound sieve occur in this calculation. -/
theorem margin {X : ℕ} (big : 2^11 ≤ X)
    (a : 100 * Nested.far Nested.base X ≤ 79 * Nested.pool Nested.base X)
    (b : 5 * nearCount X ≤ G X) : G X ≤ 100 * T X := by
  have s : G X ≤ Nested.pool Nested.base X := card_le_card (direct big)
  have h := Nested.split_pool (by omega : 5 ≤ X) Nested.base
  omega

/-- Only eventual nonemptiness is used from the cited paper. Neither
of the two product estimates is supplied by that paper. -/
theorem sufficient (positive : ∀ᶠ X : ℕ in atTop, 0 < G X)
    (caps : ∀ k, ∃ X ≥ k, 100 * Nested.far Nested.base X ≤ 79 * Nested.pool Nested.base X ∧
                      5 * nearCount X ≤ G X) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp positive
  apply TwinSpecification.unbounded.mpr
  intro n
  obtain ⟨X,big,a,c⟩ := caps (max n (max b (2^11)))
  have h := margin (by omega : 2^11 ≤ X) a c
  have pos := hb X (by omega)
  have live : 0 < T X := by omega
  obtain ⟨p,hp⟩ := card_pos.mp live
  obtain ⟨hx,tw⟩ := mem_filter.mp hp
  exact ⟨p,lt_of_le_of_lt (by omega : n ≤ X) (inside.mp hx).1,tw⟩

#print axioms direct
#print axioms admitted
#print axioms comparison
#print axioms crossing
#print axioms margin
#print axioms sufficient
end
end Calculator.ChenBridge
