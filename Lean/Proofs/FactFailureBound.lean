module
public import FactLastStep

@[expose] public section


/-! Count possible failures from pairs q ≤ r of primes. We test q*r−2
only by its small divisors, square status and two congruences. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section

def productPartner (p : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ q*r = p+2

def predecessorTest (p : ℕ) : Prop := cubeCut p ∧ twoBases p

def productSet (X : ℕ) := (band X).filter fun p =>
  productPartner p ∧ predecessorTest p

def failureSet (X : ℕ) := (productSet X).filter fun p => ¬ twoBases (p+2)
def failureCap (X : ℕ) := (failureSet X).card

theorem test_accepts_prime {p : ℕ} (pr : p.Prime) (lo : 3 < p) :
    predecessorTest p := by
  have two := retains_prime (by omega) pr
  have three : 3^(p-1) ≡ 1 [MOD p] := by
    have h := prime_passes pr [3] 3 (by simp)
    exact h.resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) lo)
  exact ⟨close_cube pr.one_lt (keep_prime pr []).1,(keep_prime pr []).2.1,two,three⟩

theorem product_iff (p : ℕ) :
    productPartner p ↔ atMostTwo (p+2) ∧ ¬ (p+2).Prime := by
  constructor
  · rintro ⟨q,r,hq,hr,_,e⟩
    rw [← e,atMostTwo,cardFactors_mul hq.ne_zero hr.ne_zero,
        cardFactors_apply_prime hq,cardFactors_apply_prime hr]
    exact ⟨by decide,Nat.not_prime_mul hq.ne_one hr.ne_one⟩
  rintro ⟨h,non⟩
  have ne : cardFactors (p+2) ≠ 1 := fun v => non (cardFactors_eq_one_iff_prime.mp v)
  have gt := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  unfold atMostTwo at h
  obtain ⟨q,r,hq,hr,w,_,e⟩ := extract_pair (by omega : 2 ≤ p+2) (by omega)
  exact ⟨q,r,hq,hr,w,e⟩

theorem failure_upper {X : ℕ} (hX : 3 ≤ X) : rejected23 X ≤ failureCap X := by
  apply card_le_card
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  obtain ⟨a,elig⟩ := mem_filter.mp mem
  obtain ⟨pos,pr⟩ := mem_filter.mp a
  have lo := (inside.mp pos).1
  have non : ¬ (p+2).Prime := fun e => no (test_accepts_prime e (by omega)).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pos,(product_iff p).mpr ⟨elig,non⟩,
    test_accepts_prime pr (by omega)⟩,no⟩

theorem predecessor_error {p X : ℕ} (hp : p ∈ productSet X)
    (non : ¬ p.Prime) : p ∈ exceptions23 X := by
  obtain ⟨a,_,cut,two⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := inside.mp a
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),
    false_positive23 (by omega) non (cube_implies_two (by omega) cut) two⟩

theorem failure_accuracy (X : ℕ) :
    failureCap X ≤ rejected23 X + (exceptions23 X).card := by
  have sub : failureSet X ⊆ ((pool23 X).filter fun p => ¬ twoBases (p+2)) ∪
      exceptions23 X := by
    intro p hp
    obtain ⟨a,fail⟩ := mem_filter.mp hp
    by_cases h : p.Prime
    · obtain ⟨m,prod,_⟩ := mem_filter.mp a
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,h⟩,
        ((product_iff p).mp prod).1⟩,fail⟩)
    exact mem_union_right _ (predecessor_error a h)
  exact (card_le_card sub).trans (card_union_le ..)

theorem factor_lower {X : ℕ} (hX : 3 ≤ X) :
    (pool23 X).card ≤ (productSet X).card + T X := by
  have sub : pool23 X ⊆ productSet X ∪ truePairs X := by
    intro p hp
    obtain ⟨a,elig⟩ := mem_filter.mp hp
    obtain ⟨m,pr⟩ := mem_filter.mp a
    have lo := (inside.mp m).1
    by_cases pi : (p+2).Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨m,pr,pi⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,(product_iff p).mpr ⟨elig,pi⟩,
      test_accepts_prime pr (by omega)⟩)
  exact (card_le_card sub).trans (card_union_le ..)

theorem from_factor_surplus
    (v : ∀ a : ℕ, ∃ X > a, (productSet X).card < (pool23 X).card) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro a
  obtain ⟨X,g,t⟩ := v (a+3)
  have := factor_lower (by omega : 3 ≤ X)
  exact ⟨X,by omega,(exact_sign X).mpr (by omega)⟩

#print axioms failure_upper
#print axioms failure_accuracy
#print axioms factor_lower
#print axioms from_factor_surplus
end
end ShiftTest.Facts
