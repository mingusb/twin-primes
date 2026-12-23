module
public import FactCancellation

@[expose] public section


/-! A monotone family of bounds for the fixed two-base failures.
Extra tests touch p only. Neither the pool nor the failure event changes. -/
namespace ShiftTest.Facts
open Classical Finset
noncomputable section

def refineAt (X : ℕ) (L : List ℕ) (A : ℕ → Prop) :=
  (productSet X).filter fun p => A p ∧ passesList L p

def measured (X : ℕ) (A : ℕ → Prop) :=
  (pool23 X).filter fun p => ¬ (p+2).Prime ∧ A p

def failsAt (p : ℕ) := ¬ twoBases (p+2)

theorem measured_failures {X : ℕ} (hx : 3 ≤ X) :
    (measured X failsAt).card = rejected23 X := by
  change (measured X failsAt).card = ((pool23 X).filter (fun p => ¬ twoBases (p+2))).card
  refine congrArg Finset.card (Finset.ext (fun p => ?_))
  constructor
  · intro a
    obtain ⟨h,_,t⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨h,t⟩
  intro a
  obtain ⟨h,t⟩ := mem_filter.mp a
  have lo := (inside.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have big : 3 < p := hx.trans_lt lo
  exact mem_filter.mpr ⟨h,fun pr => t (test_accepts_prime pr (by omega)).2,t⟩

theorem measure_le {X : ℕ} (hx : 3 ≤ X) (A : ℕ → Prop) (L : List ℕ) :
    measured X A ⊆ refineAt X L A := by
  intro p hp
  obtain ⟨a,non,f⟩ := mem_filter.mp hp
  obtain ⟨b,elig⟩ := mem_filter.mp a
  obtain ⟨m,pr⟩ := mem_filter.mp b
  have lo := (inside.mp m).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,(product_iff p).mpr ⟨elig,non⟩,
    test_accepts_prime pr (by omega)⟩,f,prime_passes pr L⟩

theorem sharpen {X : ℕ} {L M : List ℕ} (h : ∀ a ∈ L, a ∈ M) (A : ℕ → Prop) :
    refineAt X M A ⊆ refineAt X L A := by
  intro p hp
  obtain ⟨m,f,e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨m,f,fun a ha => e a (h a ha)⟩

lemma cube_factor_bound {q r b : ℕ} (hp : 0 < q) (lt : q*r < q^3) (hi : q*r ≤ b^3) :
    r ≤ b^2 := by
  apply Nat.le_of_mul_le_mul_left _ hp
  by_cases h : q ≤ b
  · refine lt.le.trans ?_
    rw [show q^3 = q*q^2 by ring]
    exact Nat.mul_le_mul_left q (Nat.pow_le_pow_left h 2)
  refine hi.trans ?_
  rw [show b^3 = b*b^2 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

lemma predecessor_exact {X b p : ℕ} {L : List ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3)
    (c : Covers L b) (m : p ∈ productSet X) (f : passesList L p) : p.Prime := by
  obtain ⟨a,_,cut,test⟩ := mem_filter.mp m
  obtain ⟨lo,hi⟩ := inside.mp a
  have big : 1 < p := lt_trans (show 1 < X by exact lt_of_lt_of_le (by decide) hx) lo
  by_contra non
  obtain ⟨q,r,hq,hr,t,eq,_⟩ := false_positive23 big
    non (cube_implies_two big cut) test
  have small := Nat.minFac_le_of_dvd hq.two_le (show q ∣ p from ⟨r,eq.symm⟩)
  have h : q*r < q^3 := eq.trans_lt (lt_of_lt_of_le cut (Nat.pow_le_pow_left small 3))
  have bound := cube_factor_bound hq.pos h (eq.le.trans (hi.trans cap))
  exact catches_pair hq hr t bound c (by rwa [eq])

theorem refine_exact {X b : ℕ} {L : List ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3)
    (c : Covers L b) (A : ℕ → Prop) : refineAt X L A = measured X A := by
  apply Subset.antisymm _ (measure_le hx A L)
  intro p hp
  obtain ⟨m,u,v⟩ := mem_filter.mp hp
  have pr := predecessor_exact hx cap c m v
  obtain ⟨a,prod,_⟩ := mem_filter.mp m
  obtain ⟨e,n⟩ := (product_iff p).mp prod
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨a,pr⟩,e⟩,n,u⟩

theorem exact_upper {X b : ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3) :
    (refineAt X (primeList b) failsAt).card = rejected23 X := by
  rw [refine_exact hx cap (primeList_covers b),measured_failures hx]

theorem finite_upper {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) :
    rejected23 X ≤ (refineAt X L failsAt).card ∧
    (refineAt X L failsAt).card ≤ failureCap X := by
  constructor
  · rw [← measured_failures hx]
    exact card_le_card (measure_le hx failsAt L)
  apply card_le_card
  intro p hp
  obtain ⟨a,f,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,f⟩

theorem measured_balance (X : ℕ) :
    (pool23 X).card = T X + (measured X (fun _ => True)).card := by
  have eq : (pool23 X).filter (fun p => (p+2).Prime) = truePairs X := by
    ext p
    constructor
    · intro h
      obtain ⟨a,t⟩ := mem_filter.mp h
      obtain ⟨m,pr⟩ := mem_filter.mp (mem_filter.mp a).1
      exact mem_filter.mpr ⟨m,pr,t⟩
    intro h
    obtain ⟨m,pr,t⟩ := mem_filter.mp h
    have two : atMostTwo (p+2) := by
      rw [atMostTwo,ArithmeticFunction.cardFactors_apply_prime t]; decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,pr⟩,two⟩,t⟩
  have no : (pool23 X).filter (fun p => ¬ (p+2).Prime) = measured X (fun _ => True) := by
    ext p
    simp [measured]
  have count := card_filter_add_card_filter_not (s:=pool23 X) (fun p => (p+2).Prime)
  rw [eq,no] at count
  exact count.symm

theorem twin_floor {X : ℕ} (hx : 3 ≤ X) (L : List ℕ) :
    (pool23 X).card ≤ T X + (refineAt X L (fun _ => True)).card := by
  rw [measured_balance]
  exact Nat.add_le_add_left (card_le_card (measure_le hx _ _)) _

theorem floor_exact {X b : ℕ} (hx : 3 ≤ X) (cap : 2*X ≤ b^3) :
    (pool23 X).card = T X + (refineAt X (primeList b) (fun _ => True)).card := by
  rw [refine_exact hx cap (primeList_covers b),measured_balance]

#print axioms twin_floor
#print axioms floor_exact
#print axioms exact_upper
#print axioms refine_exact
end
end ShiftTest.Facts
