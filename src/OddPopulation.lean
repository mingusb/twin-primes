import ShiftedIntake
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Use the negative Möbius class in Hughes, arXiv:2612.15815,
Corollary 10. The roughness cutoff is an input. The stated size of the
population in the preprint is never assumed for a larger cutoff.
Compare the case split in Ebadi, arXiv:2612.25640, Lemma 2.2. -/
namespace SingleBase.OddPopulation
open Finset ArithmeticFunction SieveFusion FactorRange
noncomputable section

def pool (Z : ℕ → ℕ) (X : ℕ) :=
  (Icc 1 X).filter fun p =>
    p.Prime ∧ Z X < (p+2).minFac ∧ moebius (p+2) = -1

theorem starts (Z : ℕ → ℕ) : primeStarts (pool Z) := by
  intro X p hp
  obtain ⟨i,a,_⟩ := mem_filter.mp hp
  exact ⟨a,(mem_Icc.mp i).2⟩

theorem test {Z : ℕ → ℕ} (input : large (pool Z))
    (missing : retention (pool Z) (fun _ => fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture :=
  one_question (starts Z) input missing

/-- If twins stop, the surviving fraction eventually falls below *every*
fixed inverse power of the logarithm. No estimate for the surviving
fraction is supplied by the population size hypothesis alone here. -/
theorem if_twins_stop {Z : ℕ → ℕ} (input : large (pool Z))
    (stop : ¬PaperLib.Nat.TwinPrimeConjecture) (d a : ℕ) :
    ∃ b, ∀ X > b,
      (Nat.log 2 X)^a * (kept (pool Z) X (fermat 2)).card * d < (pool Z X).card := by
  by_contra! no
  exact stop (test input ⟨d,a,no⟩)

theorem first_factor {n : ℕ} (h : 2 ≤ n) (neg : moebius n = -1)
    (bad : ¬ n.Prime) : n.minFac^3 ≤ n := by
  by_contra! small
  have c := ShiftParity.countLimit (k:=3) h small
  have l := cardFactors_pos_iff_one_lt.mpr h
  have a : cardFactors n ≠ 1 := fun e => bad (cardFactors_eq_one_iff_prime.mp e)
  have eq : cardFactors n = 2 := by omega
  have sf := moebius_ne_zero_iff_squarefree.mp
    (show moebius n ≠ 0 by rw [neg]; decide)
  rw [moebius_apply_of_squarefree sf,eq] at neg
  contradiction

/-- At a larger cutoff the surviving negative class is completely
identified. The condition on the cutoff is not a distribution estimate. -/
theorem cube {Z : ℕ → ℕ} {X : ℕ} (cut : X+2 < (Z X+1)^3) :
    pool Z X = (twins X).filter (fun p => Z X < p+2) := by
  ext p
  constructor
  · intro hp
    obtain ⟨w,a,l,h⟩ := mem_filter.mp hp
    have q : (p+2).Prime := by
      by_contra bad
      have small := first_factor (by omega) h bad
      exact cut.not_ge (((Nat.pow_le_pow_left l 3).trans small).trans
        (Nat.add_le_add_right (mem_Icc.mp w).2 2))
    rw [q.minFac_eq] at l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨w,a,q⟩,l⟩
  intro hp
  obtain ⟨m,l⟩ := mem_filter.mp hp
  obtain ⟨w,a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨w,a,by rwa [b.minFac_eq],moebius_apply_prime b⟩

#print axioms test
#print axioms if_twins_stop
#print axioms cube
end
end SingleBase.OddPopulation
