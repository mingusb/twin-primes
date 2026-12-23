module
public import CombinedBudget
public import LiPomerance

@[expose] public section


/-! The variable-base result as a plug-in for the prime-pair sieve. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open SieveKit SieveFusion ShiftTransfer ShiftTest

def sees (s : Screen) (A : ℕ) : Prop :=
  ∀ n, 3 < n → s.keep n = true → A^n ≡ A [MOD n]

theorem reads_base {ls : List Screen} {A : ℕ} (h : fermat A ∈ ls) :
    sees (requireAll ls) A := by
  intro n big ok
  rcases (same_test n A).mp (List.all_eq_true.mp ok _ h) with e | e
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow e (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr e).symm
  · have step := e.mul_right A
    simpa only [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),one_mul] using step

theorem any_base {s : Screen} {A X : ℕ} (hx : 3 ≤ X) (big : Large ↑(2*X+2:ℕ))
    (lo : 2 ≤ A) (hi : (A:ℝ) ≤ bitRange ↑(2*X+2:ℕ)) (h : sees s A) :
    25*((pairCount X s - T X : ℕ):ℝ) < budget X ∧
      (skipsThree s → 50*((pairCount X s - T X : ℕ):ℝ) < budget X) := by
  have a := uniform_base lo hi big
  have b : ((errs s (2*X+2)).card:ℝ) ≤ (rejects A (2*X+2)).card :=
    Nat.cast_le.mpr (card_le_card (screens h))
  unfold budget
  constructor
  · have c : ((pairCount X s - T X : ℕ):ℝ) ≤ 2*((errs s (2*X+2)).card:ℝ) := by
      exact_mod_cast (Nat.sub_le_iff_le_add'.mpr (pair_bounds hx s).2)
    linarith only [a,b,c]
  · intro skip
    have c : ((pairCount X s - T X : ℕ):ℝ) ≤ (errs s (2*X+2)).card :=
      Nat.cast_le.mpr (unique_count hx s skip)
    linarith only [a,b,c]

/-- Strict inequality matters when the numerical budget happens to be integral. -/
def rounded {X : ℕ} (s : Screen) (c : ℝ) (p : 0 < c)
    (upper : c*((pairCount X s - T X : ℕ):ℝ) < budget X) : SieveKit.Floor X :=
  lower s (⌈budget X / c⌉₊ - 1) (Nat.le_sub_one_of_lt
    (Nat.lt_ceil.mpr ((lt_div_iff₀' p).mpr upper)))

def withWheel (A : ℕ) (rs : List Screen) :=
  requireAll (fermat A :: divisor 3 :: rs)

theorem withWheel_apply (A : ℕ) (rs : List Screen) :
    sees (withWheel A rs) A ∧ skipsThree (withWheel A rs) :=
  ⟨reads_base (List.mem_cons_self), joint sieve_three _ (by simp)⟩

/-- An analytic method abstains outside its proved range. Arbitrarily
many extra screens and a different base at each interval are allowed. -/
def analytic (A : ℕ → ℕ) (rs : ℕ → List Screen) : Method := by
  classical
  exact restricted (fun X => Large ↑(2*X+2:ℕ) ∧ 2 ≤ A X ∧
    (A X:ℝ) ≤ bitRange ↑(2*X+2:ℕ)) fun X hx h =>
      rounded (withWheel (A X) (rs X)) 50 (by norm_num)
        ((any_base hx h.1 h.2.1 h.2.2 (withWheel_apply _ _).1).2 (withWheel_apply _ _).2)

/-- Supply lower bounds need only hold along an unbounded sequence. -/
theorem close_variable {s : ℕ → Screen} {A : ℕ → ℕ}
    (screens : ∀ X, 3 ≤ X → Large ↑(2*X+2:ℕ) →
      2 ≤ A X ∧ (A X:ℝ) ≤ bitRange ↑(2*X+2:ℕ) ∧ sees (s X) (A X) ∧ skipsThree (s X))
    (supply : ∀ b : ℕ, ∃ X > b, budget X ≤ 50 * pairCount X (s X)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply convert_supply s (fun _ => 50) _ supply
  intro X hx big
  obtain ⟨l,r,a,b⟩ := screens X hx big
  exact (any_base hx big l r a).2 b

#print axioms any_base
#print axioms rounded
#print axioms analytic
#print axioms close_variable

end
end SingleBase.Pom
