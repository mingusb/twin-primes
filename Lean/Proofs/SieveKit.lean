module
public import TwinPipeline

@[expose] public section


/-! Executable sieves. A method may abstain. Each count is certified for its own X. -/
namespace SieveKit
open ShiftTest ShiftTest.Facts Finset TwinPipeline

structure Floor (X : ℕ) where
  value : ℕ
  valid : value ≤ T X

abbrev Method := (X : ℕ) → 3 ≤ X → Option (Floor X)

/-- A theorem with a limited range contributes only where all its hypotheses hold. -/
def restricted (P : ℕ → Prop) [DecidablePred P]
    (build : ∀ X, 3 ≤ X → P X → Floor X) : Method :=
  fun X hx => if h : P X then some (build X hx h) else none

def choose {X : ℕ} (old : Floor X) : Option (Floor X) → Floor X
  | none => old
  | some new => ⟨max old.value new.value, max_le old.valid new.valid⟩

def compete {X : ℕ} (hx : 3 ≤ X) (start : Floor X) (ms : List Method) :=
  ms.foldl (fun r m => choose r (m X hx)) start

theorem extend {X : ℕ} (hx : 3 ≤ X) (a : Floor X) (ms ns : List Method) :
    (compete hx a ms).value ≤ (compete hx a (ms ++ ns)).value := by
  suffices h : ∀ r : Floor X, r.value ≤ (compete hx r ns).value by
    unfold compete
    rw [List.foldl_append]
    exact h _
  intro r
  induction ns generalizing r with
  | nil => exact le_rfl
  | cons m ms ih =>
    refine le_trans ?_ (ih (choose r (m X hx)))
    cases m X hx with
    | none => exact le_rfl
    | some _ => exact le_max_left _ _

theorem reports {X : ℕ} (a : Floor X) (h : 0 < a.value) :
    ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime :=
  (count_pos X).mp (h.trans_le a.valid)

structure Screen where
  keep : ℕ → Bool
  safe : ∀ p : ℕ, 3 < p → p.Prime → keep p = true

def divisor (d : ℕ) : Screen where
  keep p := decide (d = 1 ∨ d = p ∨ ¬ d ∣ p)
  safe p _ hp := decide_eq_true (by
    by_cases h : d ∣ p
    · exact (hp.eq_one_or_self_of_dvd d h).imp_right Or.inl
    · exact Or.inr (Or.inr h))

def bases (L : List ℕ) : Screen where
  keep p := decide (∀ a ∈ L, p ∣ a ∨ a^(p-1) ≡ 1 [MOD p])
  safe _ _ hp := decide_eq_true (prime_passes hp L)

def original : Screen where
  keep p := decide (p < p.minFac^3 ∧ p.sqrt^2 ≠ p ∧
    2^(p-1) ≡ 1 [MOD p] ∧ 3^(p-1) ≡ 1 [MOD p])
  safe _ h hp := decide_eq_true (test_accepts_prime hp h)

def survivors (X : ℕ) (rs : List Screen) :=
  ((Ioc X (2*X)).filter fun p =>
    (p+2).primeFactorsList.length ≤ 2 ∧ ¬ (p+2).Prime).filter
      fun p => rs.all (fun r => r.keep p)

theorem covers {X : ℕ} (hx : 3 ≤ X) (rs : List Screen) :
    measured X (fun _ => True) ⊆ survivors X rs := by
  classical
  intro p hp
  simp only [measured,pool23,primes,mem_filter] at hp
  obtain ⟨⟨⟨i,pr⟩,t⟩,h,_⟩ := hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,t,h⟩,
    List.all_eq_true.mpr fun r _ => r.safe p (hx.trans_lt (inside.mp i).1) pr⟩

def screen {X : ℕ} (hx : 3 ≤ X) (rs : List Screen) : Floor X :=
  ⟨(TwinPipeline.pool X).card - (survivors X rs).card, by
    rw [TwinPipeline.pool_eq,measured_balance]
    have := card_le_card (covers hx rs)
    omega⟩

theorem add_tests {X : ℕ} (hx : 3 ≤ X) (rs more : List Screen) :
    (screen hx rs).value ≤ (screen hx (rs ++ more)).value := by
  apply Nat.sub_le_sub_left
  apply card_le_card
  intro p hp
  obtain ⟨a,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,(Bool.and_eq_true _ _ |>.mp (List.all_append ▸ h)).1⟩

theorem compatible {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) :
    (screen hx [original, bases L]).value = floorCount X L := by
  have e : survivors X [original, bases L] = debris X L := by
    ext p
    simp [survivors,debris,original,bases,and_assoc]
  simp only [screen,e,floorCount]

def method (rs : List Screen) : Method := fun _ hx => some (screen hx rs)

def run {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) (ms : List Method) : Floor X :=
  compete hx (screen hx [original,bases L]) ms

theorem preserve {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) (ms : List Method) :
    floorCount X L ≤ (run hx L ms).value := by
  rw [← compatible hx]
  exact extend hx (screen hx [original,bases L]) [] ms

theorem complete {X b : ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3) (ms : List Method) :
    (run hx (List.range (b+1)) ms).value = T X := by
  apply le_antisymm (run hx _ ms).valid
  exact (floor_complete hx cap).symm.le.trans (preserve hx _ ms)

/-- Keep the old distribution and interval guarantees when adding count methods. -/
def combined {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) (ms : List Method)
    (bs : List FactFlow.Offer) :=
  max (FactFlow.run initial bs).lo (rate X (run hx L ms).value)

theorem integrate {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) (ms : List Method)
    {bs : List FactFlow.Offer} (ok : Checked X bs) :
    lower X L bs ≤ combined hx L ms bs ∧ combined hx L ms bs ≤ truth X :=
  ⟨max_le_max le_rfl (rate_mono (preserve hx L ms)),
    max_le (FactFlow.batch (start hx) ok).1.1 (rate_mono (run hx L ms).valid)⟩

#print axioms integrate
#print axioms extend
#print axioms add_tests
#print axioms compatible
#print axioms complete
end SieveKit
