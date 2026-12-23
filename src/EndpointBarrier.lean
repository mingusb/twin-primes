import CarmichaelGate
import SupplyThreshold

/-! Match the arithmetic predicate of 'CarmichaelGate' exactly to the
unmodified base-2 column used in 'ShiftTransfer'. The lower bound
concerns the one-number count charged to a pair; a false pair itself
requires a second successful test two places away. -/
namespace SingleBase.Gate
open ShiftTransfer ShiftTest SieveKit SieveFusion Filter Topology
noncomputable section

theorem match_test (N : ℕ) : errs (fermat 2) N = failures N := by
  ext n
  rw [errs,failures,Finset.mem_filter,Finset.mem_filter]
  refine and_congr_right fun h => ?_
  have big : 3 < n := (Finset.mem_Ioc.mp h).1
  have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < n by omega)
  rw [same_test,ShiftTest.Facts.passesBase,or_iff_right nd]

theorem obstruction (src : Source) :
    Tendsto (fun N : ℕ => Real.log (errs (fermat 2) N).card / Real.log N) atTop (𝓝 1) := by
  simp_rw [match_test]
  exact full_exponent src

theorem sandwich (src : Source) {r : ℝ} (pos : 0 < r) (less : r < 1) :
    ∀ᶠ X : ℕ in atTop,
      (X:ℝ)^r < ((errs (fermat 2) (2*X+2)).card:ℝ) ∧
      2^(Tuned.depth X)*(pairCount X (fermat 2) - T X) < X := by
  have eventual : ∀ᶠ X : ℕ in atTop, 48 ≤ Nat.log 2 (Nat.log 2 (2*X+2)) := by
    suffices aux : ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, k ≤ Nat.log 2 (Nat.log 2 (2*X+2)) from aux 48
    intro k
    filter_upwards [eventually_ge_atTop (2^(2^k:ℕ):ℕ)] with X hi
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide)
      (hi.trans (show X ≤ 2*X+2 by omega)))
  filter_upwards [eventual,power src pos less,eventually_ge_atTop 3] with X h a x
  refine ⟨a.trans_le ?_, Tuned.rate x h just_two⟩
  rw [match_test]
  have sub : failures X ⊆ failures (2*X+2) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc (le_refl _) (by omega))
  exact_mod_cast Finset.card_le_card sub

theorem no_power_law (src : Source) {r : ℝ} (pos : 0 < r) (less : r < 1) :
    ¬ ∃ K : ℝ, ∃ᶠ N : ℕ in atTop, ((errs (fermat 2) N).card:ℝ) ≤ K*(N:ℝ)^r := by
  simp_rw [match_test]
  exact no_power src pos less

#print axioms match_test
#print axioms obstruction
#print axioms sandwich
#print axioms no_power_law
end
end SingleBase.Gate
