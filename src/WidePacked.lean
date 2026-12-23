import GapPacked
import WideReal
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase
noncomputable section
theorem wide_packed {N A : ℕ} {s : Finset ℕ} {t : Screen}
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N) (wheel : ∀ n ∈ s, preSift n)
    (big : Pom.Large N) (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A)
    {f g : ℕ → ℝ} {B : ℝ} (pos : 0 ≤ B)
    (same : ∀ n ∈ s, agrees t n → f n = g n)
    (budget : ∀ n ∈ s, |f n-g n| ≤ B) :
    50 * |(∑ n ∈ s, f n)-(∑ n ∈ s, g n)| ≤
      Pom.ceiling N (Pom.strongSaving (Pom.third N)) * B := by
  have h := weighted_packed le_rfl extent (wheel_separated wheel) pos same budget
  have e : ((bandErrors t 3 N).card:ℝ) ≤ (Pom.rejects A N).card :=
    Nat.cast_le.mpr (card_le_card (Pom.screens test))
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 50)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left e (by norm_num)).trans (Pom.wide_uniform_base lo hi big).le) pos

#print axioms wide_packed
end
end PrimeWindows.Gap
