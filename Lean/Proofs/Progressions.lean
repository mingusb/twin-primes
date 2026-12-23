module
public import AfterDyadic
public import ResidueBarrier
public import Submission.PrimeGapsTheory.Sieve.Sums
public import Submission.PrimeGapsTheory.NumberTheory.Admissible
public import Submission.PrimeGapsTheory.Sieve.S1.Expansion

@[expose] public section


/-!
Keep the successful residue class in the positive sieve sum. This is the
point where a bounded-gap conclusion without the residue would lose data.
-/
namespace PrimeWindows.Gap
open Finset Filter OneProgression Progression
noncomputable section

def Excess (k : ℕ) : Prop :=
  ∀ h : Fin k → ℕ, GPYSieveS1.IsAdmissible h →
    ∀ᶠ N : ℕ in atTop, ∀ v : ZMod (PrimeGaps.sieveModulus N),
      (∀ i, ((v.val : ℤ) + h i).gcd (PrimeGaps.sieveModulus N) = 1) →
      ∃ l : (Fin k → ℕ) → ℝ,
        0 < PrimeGaps.S₂ h l N v - 1 * PrimeGaps.S₁ h l N v

theorem same_wheel (N : ℕ) : PrimeGaps.sieveModulus N = wheel (level N) := by
  rfl

theorem Excess.dyadic {k : ℕ} (pos : Excess k) : Dyadic k := by
  intro H card adm
  let h : Fin k → ℕ := H.orderEmbOfFin card
  have hi : univ.image h = H := H.image_orderEmbOfFin_univ card
  have hs : StrictMono h := (H.orderEmbOfFin card).strictMono
  have hm (i : Fin k) : h i ∈ H := hi ▸ mem_image_of_mem h (mem_univ i)
  have had : GPYSieveS1.IsAdmissible h := by
    refine ⟨hs, ?_⟩
    rw [hi]
    intro p hp
    obtain ⟨r,m,ok⟩ := adm p hp
    exact ⟨r,fun a ha e => ok a ha (Eq.trans e (Nat.mod_eq_of_lt m))⟩
  filter_upwards [pos h had] with N good
  intro c hc
  have cl : c < PrimeGaps.sieveModulus N := (same_wheel N).symm ▸ hc.1
  let v : ZMod (PrimeGaps.sieveModulus N) := c
  have compat (i : Fin k) : ((v.val : ℤ) + h i).gcd (PrimeGaps.sieveModulus N) = 1 := by
    dsimp [v]
    rw [ZMod.val_natCast_of_lt cl, ← Nat.cast_add, Int.gcd_natCast_natCast, same_wheel]
    exact hc.2 (h i) (hm i)
  obtain ⟨l, excess⟩ := good v compat
  rw [one_mul, sub_pos] at excess
  by_contra! few
  apply excess.not_ge
  unfold PrimeGaps.S₂ PrimeGaps.S₁
  apply sum_le_sum
  intro n hn
  obtain ⟨mn, ev⟩ := mem_filter.mp hn
  have res : n ≡ c [MOD wheel (level N)] := by
    rw [← same_wheel]
    exact (ZMod.natCast_eq_natCast_iff n c _).mp ev
  have small : (univ.filter fun i : Fin k => Nat.Prime (n + h i)).card ≤ 1 := by
    refine le_trans (card_le_card_of_injOn h ?_ hs.injective.injOn) (few n mn res)
    intro i mi
    exact mem_filter.mpr ⟨hm i, (mem_filter.mp mi).2⟩
  apply mul_le_of_le_one_left
  · unfold PrimeGaps.weight
    positivity
  · exact_mod_cast small


end
end PrimeWindows.Gap
