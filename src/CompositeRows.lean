import TwinSpecification
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An excess counted by proper divisors. All columns are executable.
The integer p indexes the row (p,p+2). Its left endpoint is in (X,2X]. -/
namespace CompositeRows
open Finset

def rows (X : ℕ) := Ioc X (2*X)
def sift (k X : ℕ) := (rows X).filter fun p => 2*X+2 < (p+2).minFac ^ k
def mark (n : ℕ) : Prop := n.minFac < n
instance (n : ℕ) : Decidable (mark n) := inferInstanceAs (Decidable (n.minFac < n))

/-- Directly count the rows, the two columns of marks and the double marks. -/
def R (k X : ℕ) := (sift k X).card
def L (k X : ℕ) := ((sift k X).filter mark).card
def C (k X : ℕ) := ((sift k X).filter fun p => mark (p+2)).card
def B (k X : ℕ) :=
  ((sift k X).filter fun p => mark p ∧ mark (p+2)).card

/-- H counts unmarked left cells. A restricts those rows to marked right cells. -/
def H (k X : ℕ) := ((sift k X).filter fun p => ¬ mark p).card
def A (k X : ℕ) :=
  ((sift k X).filter fun p => ¬ mark p ∧ mark (p+2)).card

/-- Independent of the sifting rule. -/
def T (X : ℕ) :=
  ((rows X).filter fun p => Nat.Prime p ∧ Nat.Prime (p+2)).card

variable {X p n k : ℕ}

theorem mark_iff_proper (hn : 2 ≤ n) :
    mark n ↔ ∃ d : ℕ, 1 < d ∧ d < n ∧ d ∣ n := by
  exact ⟨fun h => ⟨n.minFac, (Nat.minFac_prime (by omega)).one_lt,
    h, Nat.minFac_dvd n⟩, fun ⟨_,hd,hl,e⟩ =>
      lt_of_le_of_lt (Nat.minFac_le_of_dvd hd e) hl⟩

theorem unmarked (hn : 2 ≤ n) : ¬ mark n ↔ n.Prime := by
  have := Nat.minFac_le (n := n) (by omega)
  rw [Nat.prime_def_minFac, mark]
  omega

theorem passes_iff :
    2*X+2 < (p+2).minFac ^ k ↔
      ∀ d : ℕ, 1 < d → d ∣ p+2 → 2*X+2 < d ^ k := by
  exact ⟨fun h _ hd he => lt_of_lt_of_le h
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd he) k),
    fun h => h _ (Nat.minFac_prime (by omega)).one_lt (Nat.minFac_dvd _)⟩

theorem retained (hk : 2 ≤ k) (hp : X < p) (ht : (p+2).Prime) :
    2*X+2 < (p+2).minFac ^ k := by
  rw [ht.minFac_eq]
  exact lt_of_lt_of_le (by nlinarith : 2*X+2 < (p+2)^2)
    (Nat.pow_le_pow_right (by omega) hk)

theorem columns (k X : ℕ) : L k X + H k X = R k X ∧ B k X + A k X = C k X := by
  refine ⟨card_filter_add_card_filter_not mark, ?_⟩
  have t := card_filter_add_card_filter_not
    (s := (sift k X).filter fun p => mark (p+2)) mark
  simpa only [filter_filter, and_comm, B, A, C] using t

/-- Decompose H, retaining the original unsifted count T. -/
theorem partition (hk : 2 ≤ k) (hX : 1 ≤ X) : H k X = A k X + T X := by
  have e : ((sift k X).filter fun p => ¬ mark p ∧ ¬ mark (p+2)) =
      ((rows X).filter fun p => p.Prime ∧ (p+2).Prime) := by
    ext p
    simp only [sift, rows, mem_filter, mem_Ioc]
    by_cases hp : X < p
    · rw [unmarked (by omega : 2 ≤ p),unmarked (by omega : 2 ≤ p+2)]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,retained hk hp t.2.2⟩,t.2⟩⟩
    simp [hp]
  have t := card_filter_add_card_filter_not
    (s := (sift k X).filter fun p => ¬ mark p) (fun p => mark (p+2))
  rw [filter_filter,filter_filter,e] at t
  exact t.symm

/-- The subtraction-free form of inclusion-exclusion. -/
theorem identity (hk : 2 ≤ k) (hX : 1 ≤ X) :
    R k X + B k X = L k X + C k X + T X := by
  obtain ⟨l,r⟩ := columns k X
  have h := partition hk hX
  omega

theorem strict (hk : 2 ≤ k) (hX : 1 ≤ X) :
    L k X + C k X < R k X + B k X ↔
      ∃ p, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  rw [identity hk hX, Nat.lt_add_right_iff_pos, T, card_pos]
  simp only [Finset.Nonempty, mem_filter, rows, mem_Ioc, and_assoc]

/-- Neither primes nor asymptotic estimates occur in this statement. -/
def Overlap (depth : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, ∃ X > b, L (depth X) X + C (depth X) X < R (depth X) X + B (depth X) X

theorem paperLib_iff {depth : ℕ → ℕ} (h : ∀ X, 2 ≤ depth X) :
    PaperLib.Nat.TwinPrimeConjecture ↔ Overlap depth := by
  rw [TwinSpecification.unbounded]
  constructor
  · intro t b
    obtain ⟨p,hp,tw⟩ := t (b+1)
    exact ⟨p-1, by omega, (strict (h _) (by omega)).mpr ⟨p,by omega,by omega,tw⟩⟩
  · intro s b
    obtain ⟨X,hX,j⟩ := s b
    obtain ⟨p,hp,_,tw⟩ := (strict (h X) (by omega)).mp j
    exact ⟨p,lt_trans hX hp,tw⟩

theorem corollary (twins : PaperLib.Nat.TwinPrimeConjecture) :
    ∀ b : ℕ, ∃ X > b, L 8 X + C 8 X < R 8 X + B 8 X :=
  (paperLib_iff (depth := fun _ => 8) (fun _ => by decide)).mp twins

theorem converse (excess : ∀ b : ℕ, ∃ X > b, L 8 X + C 8 X < R 8 X + B 8 X) :
    PaperLib.Nat.TwinPrimeConjecture :=
  (paperLib_iff (depth := fun _ => 8) (fun _ => by decide)).mpr excess

#print axioms identity
#print axioms paperLib_iff
#print axioms corollary
#print axioms converse
end CompositeRows
