import FullLegal

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

abbrev word (H : Finset ℕ) (x : ℕ) := RootBasis.assign (roots H x)
def sizeAt (x : ℕ) (w : ℕ → Site H) (s : ↥H) :=
  ∑ q ∈ allPrimes x, if w q = some s then spanAt x q else 0

theorem axis_pos (h : Late x) (w : ℕ → Site H) :
    0 ≤ axis x w := by
  refine div_nonneg (sum_nonneg ?_) (zero_le_one.trans h.lg)
  intro q m
  unfold heightAt
  split
  · simp
  · exact log_nonneg (by exact_mod_cast (ends_rough m).2.2.one_le)

theorem lengths (h : Late x) (w : ℕ → Site H) (s : ↥H) :
    0 ≤ sizeAt x w s ∧ sizeAt x w s ≤ axis x w := by
  have l : 0 < log x := zero_lt_one.trans_le h.lg
  unfold sizeAt axis heightOf
  rw [Finset.sum_div]
  constructor
  · exact sum_nonneg fun _ m => ite_nonneg (span_nonneg h m) le_rfl
  · apply sum_le_sum
    intro q m
    unfold heightAt
    split
    · rename_i hw
      simp [hw,spanAt]
    · split
      · simp
      · exact span_nonneg h m

theorem same_axis (m : ∀ q ∈ allPrimes x, w q = z q) : axis x w = axis x z := by
  unfold axis heightOf
  rw [sum_congr rfl fun q h => congrArg (heightAt q) (m q h)]

theorem update_axis (hp : p ∈ allPrimes x) (w : ℕ → Site H) (s : Site H) :
    axis x (Function.update w p s) =
      axis x w - heightAt p (w p)/log x + heightAt p s/log x := by
  have eq : (∑ q ∈ (allPrimes x).erase p, heightAt q (Function.update w p s q)) =
      ∑ q ∈ (allPrimes x).erase p, heightAt q (w q) :=
    sum_congr rfl fun _ a => by rw [Function.update_of_ne (mem_erase.mp a).1]
  unfold axis heightOf
  rw [← add_sum_erase _ _ hp,← add_sum_erase (allPrimes x) (fun q => heightAt q (w q)) hp,
    eq,Function.update_self]
  ring

theorem hereditary (H : Finset ℕ) (h : Late x) :
    Hereditary x (roots H x).labels (word H x) := by
  intro p hp i a
  have old := acceptable h a
  let w := word H x i
  have ok : Allowed x (Function.update w p none) := by
    constructor
    · have e : 0 ≤ heightAt p (w p)/log x := by
        unfold heightAt
        split
        · simp
        · exact span_nonneg h hp
      rw [update_axis hp]
      simpa only [heightAt,ite_true,zero_div,add_zero] using
        (sub_le_self (axis x w) e).trans old.1
    · intro q m y
      by_cases g : q = p
      · simp [g] at y
      rw [Function.update_of_ne g] at y
      exact old.2 q m y
  obtain ⟨j,b,c⟩ := realize h ok
  refine ⟨j,mem_filter.mpr ⟨b,(c p hp).trans (Function.update_self ..)⟩,?_⟩
  intro q m ne
  exact ((c q m).trans (Function.update_of_ne ne none w)).symm

theorem small_step (h : Late x) (u : p ∈ tested x (1/2240)) :
    spanAt x p ≤ 0.14825 := by
  have a : (p:ℝ) ≤ (x:ℝ)^(1/2240:ℝ) :=
    (Nat.cast_le.mpr (ends_rough u).2.1).trans (Nat.floor_le (by positivity))
  have p0 : (0:ℝ)<p := by exact_mod_cast (ends_rough u).2.2.pos
  have x0 : (0:ℝ)<x := by exact_mod_cast h.pos
  refine le_trans ?_ (show (1:ℝ)/2240 ≤ 0.14825 by norm_num)
  exact (div_le_iff₀ (zero_lt_one.trans_le h.lg)).mpr ((le_rpow_iff_log_le p0 x0).mp a)

end FullRoots
end
end PrimeWindows.Gap.Frequency
