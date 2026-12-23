import FactProfiles
import ParityCalibration

/-! What assuming finitely many twins implies, and a test of whether
the known scalar inequalities alone contradict an empty prime profile. -/
namespace ShiftTest.Facts
open Finset Filter Classical ArithmeticFunction
open ShiftTest.ParityRows
noncomputable section

theorem no_twins_tail (h : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ a : ℕ, ∀ X > a, ∀ b, 0 < b → scaleOK X b → (guards X).card ≤ 2*b^3 := by
  obtain ⟨a,z⟩ := (finite_direction _ root_large).mp h
  refine ⟨a,?_⟩
  intro X ha b hb cap
  have empty := z X ha
  rw [exact_set (root_large X)] at empty
  have s := (sandwich hb cap).2
  rwa [T,empty,card_empty,zero_add] at s

theorem no_twins_score (h : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ a : ℕ, ∀ X > a, ∀ p ∈ primes X, ∀ bases, largeEnough X bases →
      ¬ decode (profile (readings bases) p) := by
  obtain ⟨a,z⟩ := (finite_direction _ root_large).mp h
  refine ⟨a,?_⟩
  intro X ha p mem bases ok accept
  have present : p ∈ selected X bases := mem_filter.mpr ⟨mem,(observed _ _).mp accept⟩
  rw [exact_set ok,← exact_set (root_large X),z X ha] at present
  exact notMem_empty _ present

/-- An even count of prime factors rules out the accepted profile, no
matter how many extra observations one adds to the table. -/
theorem comparison_rejects {X p : ℕ} (h : p ∈ band X)
    (par : cardFactors (p+2) % 2 = 0) {bases : List ℕ} (ok : largeEnough X bases) :
    ¬ decode (profile (readings bases) p) := by
  intro yes
  have lim := (inside.mp h).2
  have t := (exact_test ok (by omega) (by omega)).mp ((observed _ _).mp yes)
  rw [cardFactors_apply_prime t] at par
  omega

/-- The volume estimates here concern a comparison population. Its
predecessors p need not be prime. It satisfies both scalar inequalities
with no accepted profiles. This does not produce a counterexample for
the actual sequence of shifted primes. -/
theorem scalar_room {g : ℕ → ℝ} {v₃ v₄ : ℝ} (v : Volumes g v₃ v₄) :
    ∀ᶠ X in atTop, 1.62 ≤ 2 * (loose g 0 X / unit X) ∧
        2 * (strict g 0 X / unit X) ≤ balancedCoefficient ∧
        (∀ p ∈ band X, cardFactors (p+2) % 2 = 0 →
          ∀ bases, largeEnough X bases → ¬ decode (profile (readings bases) p)) := by
  filter_upwards [same_bounds v] with X h
  exact ⟨h.1,h.2.1,fun _ hp e _ ok => comparison_rejects hp e ok⟩

#print axioms no_twins_tail
#print axioms no_twins_score
#print axioms comparison_rejects
#print axioms scalar_room
end
end ShiftTest.Facts
