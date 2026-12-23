import FactErrorBudget

/-! Delete classes of products from both counts. The exact error after
cancellation counts composite predecessors rather than possible twins. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section

def eligiblePool (X : ℕ) (A : ℕ → Prop) :=
  (pool23 X).filter fun p => A (p+2)

def products (X : ℕ) (A : ℕ → Prop) :=
  (productSet X).filter fun p => A (p+2)

def extras (X : ℕ) (A : ℕ → Prop) :=
  (products X A).filter fun p => ¬ p.Prime

def keepsPrimes (X : ℕ) (A : ℕ → Prop) :=
  ∀ p ∈ band X, (p+2).Prime → A (p+2)

theorem cancel {X : ℕ} (hx : 3 ≤ X) {A : ℕ → Prop} (safe : keepsPrimes X A) :
    (eligiblePool X A).card + (extras X A).card = T X + (products X A).card := by
  have yes : (eligiblePool X A).filter (fun p => (p+2).Prime) = truePairs X := by
    ext p
    constructor
    · intro h
      obtain ⟨a,p2⟩ := mem_filter.mp h
      obtain ⟨b,pr⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1
      exact mem_filter.mpr ⟨b,pr,p2⟩
    intro h
    obtain ⟨m,pr,p2⟩ := mem_filter.mp h
    have e : atMostTwo (p+2) := by rw [atMostTwo,cardFactors_apply_prime p2]; decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,pr⟩,e⟩,
      safe p m p2⟩,p2⟩
  have no : (eligiblePool X A).filter (fun p => ¬ (p+2).Prime) =
      (products X A).filter Nat.Prime := by
    ext p
    simp only [eligiblePool,pool23,products,productSet,primes,mem_filter,product_iff]
    constructor
    · rintro ⟨⟨⟨⟨a,hp⟩,e⟩,g⟩,n⟩
      have lo := (inside.mp a).1
      exact ⟨⟨⟨a,⟨e,n⟩,test_accepts_prime hp (by omega)⟩,g⟩,hp⟩
    rintro ⟨⟨⟨a,⟨e,n⟩,_⟩,g⟩,hp⟩
    exact ⟨⟨⟨⟨a,hp⟩,e⟩,g⟩,n⟩
  have i := card_filter_add_card_filter_not (s:=eligiblePool X A) (fun p => (p+2).Prime)
  rw [yes,no] at i
  rw [← i,add_assoc,extras,card_filter_add_card_filter_not]
  rfl

theorem extras_bound (X : ℕ) (A : ℕ → Prop) :
    (extras X A).card ≤ (exceptions23 X).card := by
  apply card_le_card
  intro p hp
  obtain ⟨a,non⟩ := mem_filter.mp hp
  exact predecessor_error (mem_filter.mp a).1 non

theorem tightening {X : ℕ} (hx : 3 ≤ X) {A B : ℕ → Prop}
    (sa : keepsPrimes X A) (sb : keepsPrimes X B) (finer : ∀ n, B n → A n) :
    (eligiblePool X A).card + (products X B).card ≤
      (eligiblePool X B).card + (products X A).card := by
  have h : extras X B ⊆ extras X A := by
    intro p hp
    obtain ⟨a,non⟩ := mem_filter.mp hp
    obtain ⟨v,b⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨v,finer _ b⟩,non⟩
  have := card_le_card h
  have := cancel hx sa
  have := cancel hx sb
  omega

def removeSmall (y n : ℕ) := y < n.minFac

theorem safe_cut {X y : ℕ} (h : y ≤ X+2) : keepsPrimes X (removeSmall y) := by
  intro p hp t
  have := (inside.mp hp).1
  rw [removeSmall,t.minFac_eq]
  omega

theorem matched_windows (cut : ℕ → ℕ) (ok : ∀ X, cut X ≤ X+2)
    (room : ∀ b : ℕ, ∃ X > b, (products X (removeSmall (cut X))).card <
        (eligiblePool X (removeSmall (cut X))).card) : PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro b
  obtain ⟨X,m,v⟩ := room (b+3)
  have := cancel (by omega : 3 ≤ X) (safe_cut (ok X))
  exact ⟨X,by omega,(exact_sign X).mpr (by omega)⟩

#print axioms cancel
#print axioms tightening
#print axioms matched_windows
end
end ShiftTest.Facts
