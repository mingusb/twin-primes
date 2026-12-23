import GapScreens
import Pomerance

/-! Each composite passing the screen inside a consecutive gap belongs to
one such interval at most. Pay once, however many interior positions
were searched. No model for independence of test results is required. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase
noncomputable section

def seenBetween (t : Screen) (n : ℕ) : Finset ℕ :=
  (Ioo n (n+156)).filter (fun p => t.keep p = true)

def isolatedCost (s : Finset ℕ) (b : ℕ → ℝ) (t : Screen) (cut : ℝ) :=
  ∑ n ∈ s, if t.keep n = true ∧ t.keep (n+156) = true
    then max 0 (b n-cut*(seenBetween t n).card) else 0

theorem separate_interiors {i j : ℕ} {t : Screen} (lt : i < j)
    (a : Consecutive i (i+156)) (b : Consecutive j (j+156)) :
    Disjoint (seenBetween t i) (seenBetween t j) := by
  have g : i+156 ≤ j := le_of_not_gt fun h => a.2.2.2 j lt h b.1
  apply disjoint_left.mpr
  intro v x y
  have l := mem_Ioo.mp (mem_filter.mp x).1
  have r := mem_Ioo.mp (mem_filter.mp y).1
  omega

def trueEnds (s : Finset ℕ) := s.filter (fun n => Consecutive n (n+156))

theorem one_charge {s : Finset ℕ} {N : ℕ} (t : Screen)
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N) :
    (∑ n ∈ trueEnds s, (seenBetween t n).card) ≤ (errs t N).card := by
  have dis : Set.PairwiseDisjoint (↑(trueEnds s) : Set ℕ) (seenBetween t) := by
    intro i hi j hj h
    have a := (mem_filter.mp (show i ∈ trueEnds s from hi)).2
    have b := (mem_filter.mp (show j ∈ trueEnds s from hj)).2
    rcases lt_or_gt_of_ne h with e|e
    · exact separate_interiors e a b
    · exact (separate_interiors e b a).symm
  rw [← card_biUnion dis]
  apply card_le_card
  intro p hp
  obtain ⟨n,hn,m⟩ := mem_biUnion.mp hp
  obtain ⟨ns,a⟩ := mem_filter.mp hn
  obtain ⟨r,y⟩ := mem_filter.mp m
  obtain ⟨l,u⟩ := mem_Ioo.mp r
  have b := extent n ns
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),y,a.2.2.2 p l u⟩

theorem isolation {s : Finset ℕ} {N : ℕ} {b : ℕ → ℝ} (t : Screen)
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N)
    {cut E : ℝ} (pos : 0 ≤ cut) (bound : ((errs t N).card:ℝ) ≤ E) :
    charge s b ≤ isolatedCost s b t cut + cut*E := by
  have card : ((∑ n ∈ trueEnds s, (seenBetween t n).card : ℕ):ℝ) ≤ E :=
    (Nat.cast_le.mpr (one_charge t extent)).trans bound
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left card pos))
  simp only [Nat.cast_sum,trueEnds,mul_sum,sum_filter]
  unfold charge isolatedCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have low := (extent n hn).1
  by_cases h : Consecutive n (n+156)
  · have e : t.keep n = true ∧ t.keep (n+156) = true :=
      ⟨t.safe _ low h.1,t.safe _ (by omega) h.2.1⟩
    simp only [toll,ite_eq_left h,ite_eq_left e,mul_one]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  · simp only [toll,ite_eq_right h,mul_zero]
    split <;> simp

theorem tune_errors {s : Finset ℕ} {N j a m u : ℕ} {b : ℕ → ℝ}
    {t : Screen} (test : usesTwo t) (ticket : Tuned.Ticket N j a m u)
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N) {cut : ℝ} (pos : 0 ≤ cut) :
    charge s b ≤ isolatedCost s b t cut + cut*(((2*j+4)*N:ℝ)/2^a) := by
  refine isolation t extent pos ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast Tuned.bound test ticket

theorem base_two_errors {s : Finset ℕ} {N : ℕ} {b : ℕ → ℝ}
    {t : Screen} (test : usesTwo t) (big : Pom.Large N)
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N) {cut : ℝ} (pos : 0 ≤ cut) :
    charge s b ≤ isolatedCost s b t cut +
      cut*(Pom.ceiling N (Pom.saving (Pom.third N))/50) := by
  refine isolation t extent pos ?_
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact (Pom.fixed_base test big).le

#print axioms one_charge
#print axioms isolation
#print axioms tune_errors
#print axioms base_two_errors
end
end PrimeWindows.Gap
