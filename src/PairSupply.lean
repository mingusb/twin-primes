import PairTally
import FermatBank

/-! Quantitative inputs to the final deduction. The upper bound on
errors is unconditional, the required joint lower bound is open. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTest ShiftTransfer SieveKit SieveFusion Filter

def budget (X : ℕ) := ceiling (2*X+2) (saving (third ↑(2*X+2:ℕ)))

theorem false_pair {X : ℕ} (hx : 3 ≤ X) (big : Large ↑(2*X+2:ℕ))
    {s : Screen} (test : usesTwo s) :
    25*(((pairCount X s - T X : ℕ)):ℝ) < budget X := by
  have p : (((pairCount X s - T X : ℕ)):ℝ) ≤ 2*((errs s (2*X+2)).card:ℝ) := by
    exact_mod_cast (Nat.sub_le_iff_le_add'.mpr (pair_bounds hx s).2)
  unfold budget
  linarith only [p,fixed_base test big]

theorem false_pair_three {X : ℕ} (hx : 3 ≤ X) (big : Large ↑(2*X+2:ℕ))
    {s : Screen} (test : usesTwo s) (skip : skipsThree s) :
    50*(((pairCount X s - T X : ℕ)):ℝ) < budget X :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (unique_count hx s skip))
    (by norm_num : (0:ℝ) ≤ 50)).trans_lt (fixed_base test big)

theorem eventually_big : ∀ᶠ X : ℕ in atTop, Large ↑(2*X+2:ℕ) := by
  have t : Tendsto (fun X : ℕ => ((2*X+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (show id ≤ fun X : ℕ => 2*X+2 from fun X => by change X ≤ 2*X+2; omega) tendsto_id)
  exact t.eventually eventually_large

/-- Any interval-dependent coefficient backed by the applicable proof
can be used. The premise must apply arbitrarily far out. -/
theorem convert_supply (s : ℕ → Screen) (c : ℕ → ℝ)
    (proof : ∀ X, 3 ≤ X → Large ↑(2*X+2:ℕ) →
      c X * (((pairCount X (s X) - T X : ℕ)):ℝ) < budget X)
    (supply : ∀ b : ℕ, ∃ X > b, budget X ≤ c X * pairCount X (s X)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro b
  obtain ⟨K,hK⟩ := eventually_atTop.1 eventually_big
  obtain ⟨X,high,large⟩ := supply (max b (max 3 K))
  have x := max_lt_iff.mp high
  have y := max_lt_iff.mp x.2
  refine ⟨X,x.1,(TwinClosure.gap_iff X).mpr (Nat.pos_of_ne_zero ?_)⟩
  intro e
  have f := proof X y.1.le (hK X y.2.le)
  rw [e,Nat.sub_zero] at f
  exact f.not_ge large

theorem from_base_two
    (h : ∀ b : ℕ, ∃ X > b, budget X ≤ 25 * pairCount X (fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture :=
  convert_supply (fun _ => fermat 2) (fun _ => 25)
    (fun _ hx big => false_pair hx big just_two) h

theorem from_two_and_three
    (h : ∀ b : ℕ, ∃ X > b, budget X ≤ 50 * pairCount X (Bank.guard [fermat 3])) :
    PaperLib.Nat.TwinPrimeConjecture :=
  convert_supply (fun _ => Bank.guard [fermat 3]) (fun _ => 50)
    (fun _ hx big => false_pair_three hx big (Bank.enforced [fermat 3])
      (joint fermat_three [fermat 2,fermat 3] (by simp))) h

#print axioms false_pair
#print axioms false_pair_three
#print axioms from_base_two
#print axioms from_two_and_three

end
end SingleBase.Pom
