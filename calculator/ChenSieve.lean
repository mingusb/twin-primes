import ChenProducts
import Mathlib.NumberTheory.SelbergSieve

/-! An exact use of Mathlib's Selberg sieve on products minus two.
All support sets are finite. Sign cancellation is preserved in the remainder. -/
namespace Calculator.ChenBridge.Sieve
open Finset ArithmeticFunction BoundingSieve ShiftTest Filter
open Classical PrimeWindows.Benchmark
noncomputable section

/-- One invertible residue class out of φ(d). The value at zero is zero. -/
def density : ArithmeticFunction ℝ := ⟨fun d => (d.totient:ℝ)⁻¹, by simp⟩

theorem multiplicative : density.IsMultiplicative := by
  constructor
  · change (Nat.totient 1:ℝ)⁻¹ = 1
    simp
  · intro m n cop
    change (Nat.totient (m*n):ℝ)⁻¹ = (m.totient:ℝ)⁻¹ * (n.totient:ℝ)⁻¹
    rw [Nat.totient_mul cop, Nat.cast_mul, mul_inv]

structure Moduli (X : ℕ) where
  P : ℕ
  clean : Squarefree P
  size : ∀ p : ℕ, p.Prime → p ∣ P → 2 < p ∧ p ≤ X

def model {X : ℕ} (m : Moduli X) (B : Finset ℕ) : BoundingSieve where
  support := B
  prodPrimes := m.P
  prodPrimes_squarefree := m.clean
  weights := fun _ => 1
  weights_nonneg := fun _ => by norm_num
  totalMass := B.card
  nu := density
  nu_mult := multiplicative
  nu_pos_of_prime := by
    intro p hp dv
    have h := (m.size p hp dv).1
    change (0:ℝ) < (p.totient:ℝ)⁻¹
    rw [Nat.totient_prime hp]
    exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  nu_lt_one_of_prime := by
    intro p hp dv
    have h := (m.size p hp dv).1
    change (p.totient:ℝ)⁻¹ < 1
    rw [Nat.totient_prime hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < p-1 by omega))

def signedError (s : BoundingSieve) (w : ℕ → ℝ) :=
  ∑ d ∈ s.prodPrimes.divisors, w d * s.rem d

theorem signed (s : BoundingSieve) (w : ℕ → ℝ) (ok : IsUpperMoebius w) :
    s.siftedSum ≤ s.totalMass * s.mainSum w + signedError s w := by
  refine (siftedSum_le_sum_of_upperMoebius w ok).trans_eq ?_
  unfold mainSum signedError
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [multSum_eq_main_err]
  ring

def primesIn (X : ℕ) (B : Finset ℕ) := B ∩ primes X

theorem passes {X : ℕ} (m : Moduli X) (B : Finset ℕ) :
    ((primesIn X B).card : ℝ) ≤ (model m B).siftedSum := by
  have sub : primesIn X B ⊆ B.filter fun d => m.P.Coprime d := by
    intro p h
    obtain ⟨mem,pr⟩ := mem_inter.mp h
    obtain ⟨b,pP⟩ := mem_filter.mp pr
    have gt := (inside.mp b).1
    refine mem_filter.mpr ⟨mem,(pP.coprime_iff_not_dvd.mpr fun dv => ?_).symm⟩
    exact gt.not_ge (m.size p pP dv).2
  change _ ≤ ∑ d ∈ B, if m.P.Coprime d then (1:ℝ) else 0
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card sub)

structure Box (X : ℕ) where
  B : Finset ℕ
  m : Moduli X
  w : ℕ → ℝ
  valid : IsUpperMoebius w

def main {X : ℕ} (b : Box X) := (b.B.card:ℝ) * (model b.m b.B).mainSum b.w
def error {X : ℕ} (b : Box X) := signedError (model b.m b.B) b.w

def squared {X : ℕ} (B : Finset ℕ) (m : Moduli X) (v : ℕ → ℝ) (h : v 1 = 1) :
    Box X := ⟨B,m,lambdaSquared v,upperMoebius_lambdaSquared v h⟩

theorem estimate {X : ℕ} (b : Box X) :
    ((primesIn X b.B).card : ℝ) ≤ main b + error b :=
  (passes b.m b.B).trans (signed _ b.w b.valid)

/-- The supports may overlap. No disjointness or independence is used. -/
theorem cover {X : ℕ} {S : Finset ℕ} {ι : Type} (I : Finset ι) (b : ι → Box X)
    (pr : S ⊆ primes X) (hit : ∀ p ∈ S, ∃ i ∈ I, p ∈ (b i).B) :
    (S.card:ℝ) ≤ ∑ i ∈ I, main (b i) + ∑ i ∈ I, error (b i) := by
  have sub : S ⊆ I.biUnion fun i => primesIn X (b i).B := by
    intro p hp
    obtain ⟨i,hi,m⟩ := hit p hp
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨m,pr hp⟩⟩
  rw [←sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (s:=I) (fun i _ => estimate (b i)))
  rw [←Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)

def tripleSet (X : ℕ) :=
  (Nested.rows strict X).filter (fun p => cardFactors (p+2) = 3)

theorem triples_pr (X : ℕ) : tripleSet X ⊆ primes X :=
  Subset.trans (filter_subset _ _) (filter_subset _ _)

theorem close_pr (X : ℕ) : Local.strip X ⊆ primes X :=
  Subset.trans (filter_subset _ _) (filter_subset _ _)

/-- An external sieve calculation supplies finite covers and bounds on
the main sum and signed error separately. No count estimate is assumed. -/
def priced (S : ℕ → Finset ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ (n : ℕ) (b : Fin n → Box X),
    (∀ p ∈ S X, ∃ i, p ∈ (b i).B) ∧
    (∑ i, main (b i)) ≤ (c+ε)*forecast X ∧
    (∑ i, error (b i)) ≤ ε*forecast X

theorem deduce {S : ℕ → Finset ℕ} {c : ℝ} (subset : ∀ X, S X ⊆ primes X)
    (input : priced S c) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((S X).card:ℝ) ≤ (c+ε)*forecast X := by
  filter_upwards [input _ (half_pos pos)] with X h
  obtain ⟨n,b,hit,m,e⟩ := h
  have hi := cover univ b (subset X) (by simpa using hit)
  linarith only [hi,m,e]

/-- Signed lower weights are allowed on the shifted prime sequence.
The density term and the remainder are evaluated separately. -/
structure Lower (X : ℕ) where
  divisors : Finset ℕ
  weight : ℕ → ℝ
  valid : ∀ p ∈ band X, Odd p →
    (∑ d ∈ divisors, if d ∣ p+2 then weight d else (0:ℝ)) ≤
      if Nested.keep strict X p then 1 else 0

def classSize (X d : ℕ) := ∑ p ∈ primes X, if d ∣ p+2 then (1:ℝ) else 0

def lowerMain {X : ℕ} (l : Lower X) :=
  ∑ d ∈ l.divisors, l.weight d * (density d * (primes X).card)

def lowerError {X : ℕ} (l : Lower X) :=
  ∑ d ∈ l.divisors, l.weight d * (classSize X d - density d * (primes X).card)

theorem lower {X : ℕ} (big : 2 ≤ X) (l : Lower X) :
    lowerMain l + lowerError l ≤ (Nested.rows strict X).card := by
  rw [lowerMain,lowerError,←sum_add_distrib]
  calc
    _ = ∑ d ∈ l.divisors, l.weight d * classSize X d := by
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ p ∈ primes X, ∑ d ∈ l.divisors, if d ∣ p+2 then l.weight d else 0 := by
      simp only [classSize,mul_sum,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
    _ ≤ ∑ p ∈ primes X, if Nested.keep strict X p then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨b,pr⟩ := mem_filter.mp hp
      have lt := (inside.mp b).1
      exact l.valid p b (pr.odd_of_ne_two (by omega))
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

def pricedLower : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ l : Lower X,
    (survivorPrice-ε)*forecast X ≤ lowerMain l ∧
    -(ε*forecast X) ≤ lowerError l

/-- The distribution bounds are explicit premises. The deductions apply
to actual prime counts in the same intervals. -/
theorem three_estimates (lo : pricedLower)
    (t : priced tripleSet triplePrice)
    (c : priced Local.strip (4*Real.log (101/99))) : Inputs := by
  refine ⟨?_,deduce triples_pr t,deduce close_pr c⟩
  intro ε pos
  filter_upwards [lo _ (half_pos pos),eventually_ge_atTop 2] with X h big
  obtain ⟨l,m,e⟩ := h
  linarith only [m,e,lower big l]

theorem with_far (lo : pricedLower)
    (t : priced tripleSet triplePrice)
    (c : priced Local.strip (4*Real.log (101/99)))
    (f : ∀ k, ∃ X ≥ k, 5000*Nested.far Nested.base X ≤ 4001*Nested.pool Nested.base X) :
    PaperLib.Nat.TwinPrimeConjecture :=
  from_share (three_estimates lo t c) f

#print axioms lower
#print axioms three_estimates
#print axioms with_far
#print axioms estimate
#print axioms cover
#print axioms deduce
end
end Calculator.ChenBridge.Sieve
