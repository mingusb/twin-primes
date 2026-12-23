module
public import FactBasis

@[expose] public section


/-! Exact classification from a variable number of arithmetic observations.
No estimate about how often any profile occurs enters these equivalences. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section
set_option exponentiation.threshold 512

def largeEnough (X : ℕ) (bases : List ℕ) : Prop :=
  ∃ b, scaleOK X b ∧ Covers bases b

def keep (bases : List ℕ) (n : ℕ) : Prop :=
  closeFactors n ∧ n.sqrt ^ 2 ≠ n ∧ passesList bases n

theorem keep_prime {n : ℕ} (hn : n.Prime) (bases : List ℕ) : keep bases n := by
  refine ⟨?_,?_,prime_passes hn bases⟩
  · rw [closeFactors,hn.minFac_eq]
    exact Nat.pow_le_pow_right hn.pos (by decide)
  intro e
  have h : n.sqrt ≠ 1 := by
    intro u
    rw [u,one_pow] at e
    exact hn.ne_one e.symm
  rw [sq] at e
  exact Nat.not_prime_mul h h (e.symm ▸ hn)

theorem exact_test {X n : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (hn : 1 < n) (hn' : n ≤ 2*X+2) : keep bases n ↔ n.Prime := by
  refine ⟨?_,fun h => keep_prime h _⟩
  rintro ⟨cut,ns,allB⟩
  by_contra bad
  have k := ShiftParity.countLimit (k:=3) hn (close_cube hn cut)
  have j := cardFactors_pos_iff_one_lt.mpr hn
  have l : cardFactors n ≠ 1 := fun z => bad (cardFactors_eq_one_iff_prime.mp z)
  obtain ⟨q,r,hq,hr,w,a,m⟩ := extract_pair hn (by omega)
  obtain ⟨b,cap,full⟩ := ok
  have c := pair_cap hn hn' a m cut cap
  rcases w.eq_or_lt with e | lt
  · rw [e] at m
    apply ns
    rw [← m, Nat.sqrt_eq,sq]
  exact catches_pair hq hr lt c full (by rwa [m])

def selected (X : ℕ) (bases : List ℕ) :=
  (primes X).filter fun p => keep bases (p+2)

theorem exact_set {X : ℕ} {bases : List ℕ} (ok : largeEnough X bases) :
    selected X bases = (band X).filter Twins := by
  ext p
  simp only [selected,primes,Twins,mem_filter]
  constructor
  · rintro ⟨⟨a,c⟩,h⟩
    have := (inside.mp a).2
    exact ⟨a,c,(exact_test ok (by omega) (by omega)).mp h⟩
  rintro ⟨a,c,h⟩
  exact ⟨⟨a,c⟩,keep_prime h _⟩

theorem both_directions (table : ℕ → List ℕ) (ok : ∀ X, largeEnough X (table X)) :
    PaperLib.Nat.TwinPrimeConjecture ↔
      ∀ a : ℕ, ∃ X > a, 0 < (selected X (table X)).card := by
  rw [turn_iff]
  simp only [exact_sign,exact_set (ok _),T]

theorem finite_direction (table : ℕ → List ℕ) (ok : ∀ X, largeEnough X (table X)) :
    ¬ PaperLib.Nat.TwinPrimeConjecture ↔
      ∃ a : ℕ, ∀ X > a, selected X (table X) = ∅ := by
  rw [both_directions table ok]
  push Not
  simp

def primeList (b : ℕ) := ((range (b+1)).filter Nat.Prime).toList

theorem primeList_covers (b : ℕ) : Covers (primeList b) b := by
  intro a h l
  simp [primeList,h,show a < b+1 by omega]

theorem scale_exists (X : ℕ) : ∃ b, scaleOK X b := by
  refine ⟨2*X+2, ?_⟩
  rw [scaleOK,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

def root (X : ℕ) := Nat.find (scale_exists X)

theorem root_minimal (X b : ℕ) : root X ≤ b ↔ (2*X+2)^101 ≤ b^400 := by
  constructor
  · intro h
    have s : scaleOK X (root X) := Nat.find_spec (scale_exists X)
    rw [scaleOK,← pow_mul] at s
    exact s.trans (Nat.pow_le_pow_left h 400)
  intro h
  exact Nat.find_min' (scale_exists X) (by rwa [scaleOK,← pow_mul])

theorem root_large (X : ℕ) : largeEnough X (primeList (root X)) :=
  ⟨root X, Nat.find_spec (scale_exists X), primeList_covers _⟩

#print axioms root_minimal
#print axioms exact_test
#print axioms exact_set
#print axioms both_directions
#print axioms finite_direction
#print axioms root_large
end
end ShiftTest.Facts
