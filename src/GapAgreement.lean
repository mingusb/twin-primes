import GapBand

/-! Transfer arbitrary weighted observations of whole short windows,
including jointly evaluated endpoint and vacancy tests. One account
covers all tests, no factor for the number of tests in the bank. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase
noncomputable section

def agrees (t : Screen) (n : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ 156 → (t.keep (n+h) = true ↔ Nat.Prime (n+h))

def changed (s : Finset ℕ) (t : Screen) := s.filter fun n => ¬agrees t n

theorem changed_count {x N : ℕ} {s : Finset ℕ} (t : Screen) (large : 3 ≤ x)
    (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N) :
    (changed s t).card ≤ 157 * (bandErrors t x N).card := by
  suffices h : ∀ m : ℕ, 156 < m → (changed s t).card ≤ m * (bandErrors t x N).card from
    h 157 (by decide)
  intro m hm
  let E := bandErrors t x N
  let R := fun h => E.image (fun n => n-h)
  have sub : changed s t ⊆ (range m).biUnion R := by
    intro n hn
    obtain ⟨sn,a⟩ := mem_filter.mp hn
    have b := extent n sn
    by_contra out
    apply a
    intro i hi
    refine ⟨?_,t.safe _ (by omega)⟩
    intro yes
    by_contra nope
    apply out
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨n+i,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),yes,nope⟩,
      Nat.add_sub_cancel ..⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i ∈ range m, E.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [E]

theorem weighted_change {x N : ℕ} {s : Finset ℕ} {t : Screen}
    (large : 3 ≤ x) (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N)
    {f g : ℕ → ℝ} {B : ℝ} (pos : 0 ≤ B)
    (same : ∀ n ∈ s, agrees t n → f n = g n)
    (budget : ∀ n ∈ s, |f n-g n| ≤ B) :
    |(∑ n ∈ s, f n)-(∑ n ∈ s, g n)| ≤ 157 * ((bandErrors t x N).card:ℝ) * B := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ s, if ¬agrees t n then B else 0 := by
      apply sum_le_sum
      intro n sn
      by_cases a : agrees t n
      · simp [a,same n sn a]
      · simpa only [ite_eq_left a] using budget n sn
    _ = ((changed s t).card:ℝ) * B := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast changed_count t large extent) pos

#print axioms weighted_change
end
end PrimeWindows.Gap
