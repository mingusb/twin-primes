import FactFive

/-! Universal first-failure accounting. Only rules with proofs of prime
preservation are allowed in the lower bound. No independence assumption. -/
namespace ShiftTest.Facts
open Finset Classical
noncomputable section

structure Rule where
  pass : ℕ → Prop
  sound : ∀ n : ℕ, n.Prime → pass n

def cutoffRule : Rule := ⟨closeFactors,fun _ hn => (keep_prime hn []).1⟩
def squareRule : Rule := ⟨fun n => n.sqrt^2 ≠ n,fun _ hn => (keep_prime hn []).2.1⟩
def fermatRule (a : ℕ) : Rule :=
  ⟨passesBase a, fun _ hn => prime_passes hn [a] a (by simp)⟩

def applyRule (r : Rule) (S : Finset ℕ) := S.filter fun p => r.pass (p+2)

def survive (S : Finset ℕ) (rs : List Rule) :=
  S.filter fun p => ∀ r ∈ rs, r.pass (p+2)

def eliminated : Finset ℕ → List Rule → ℕ
  | _, [] => 0
  | S, r::rs => (S.filter fun p => ¬ r.pass (p+2)).card + eliminated (applyRule r S) rs

theorem first_failure (S : Finset ℕ) (rs : List Rule) :
    eliminated S rs + (survive S rs).card = S.card := by
  induction rs generalizing S with
  | nil => simp [survive,eliminated]
  | cons r rs ih =>
    have tail : survive S (r::rs) = survive (applyRule r S) rs := by
      ext p
      simp [survive,applyRule,or_imp,forall_and,and_assoc]
    rw [eliminated,tail,add_assoc,ih,add_comm]
    exact card_filter_add_card_filter_not (s:=S) (fun p => r.pass (p+2))

def completeRules (bases : List ℕ) :=
  cutoffRule :: squareRule :: bases.map fermatRule

theorem survives_exact {X : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (more : List Rule) :
    survive (looseRows X) (completeRules bases ++ more) = truePairs X := by
  ext p
  have shape : ∀ n : ℕ,
      (∀ r ∈ completeRules bases, r.pass n) ↔ keep bases n := by
    intro n
    simp [completeRules,cutoffRule,squareRule,fermatRule,keep,passesList,or_imp,forall_and]
  simp only [survive,mem_filter,List.mem_append,or_imp,forall_and,shape]
  constructor
  · rintro ⟨u,h,_⟩
    have a := (mem_filter.mp u).1
    rw [truePairs,← exact_set ok]
    exact mem_filter.mpr ⟨a,h⟩
  intro v
  have tw := (mem_filter.mp v).2.2
  have good : p ∈ selected X bases := by rwa [exact_set ok]
  have w := mem_filter.mp good
  exact ⟨strict_subset X (mem_filter.mpr ⟨w.1,w.2.1⟩),w.2,fun r _ => r.sound _ tw⟩

theorem checked_total {X : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (more : List Rule) :
    eliminated (looseRows X) (completeRules bases ++ more) + T X = (looseRows X).card := by
  have h := first_failure (looseRows X) (completeRules bases ++ more)
  rwa [survives_exact ok] at h

theorem pass_surplus (table : ℕ → List ℕ) (ok : ∀ X, largeEnough X (table X))
    (more : ℕ → List Rule) :
    PaperLib.Nat.TwinPrimeConjecture ↔
    ∀ a : ℕ, ∃ X > a, eliminated (looseRows X) (completeRules (table X) ++ more X) <
      (looseRows X).card := by
  have h (X : ℕ) : eliminated (looseRows X) (completeRules (table X) ++ more X) <
      (looseRows X).card ↔ 0 < T X := by
    have := checked_total (ok X) (more X)
    omega
  rw [turn_iff]
  simp only [h,exact_sign]

#print axioms first_failure
#print axioms survives_exact
#print axioms checked_total
#print axioms pass_surplus
end
end ShiftTest.Facts
