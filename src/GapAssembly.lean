import GapTag73
import GapBlockCount
import GapLedger154

/-! The count of different 156 starts and the count of different
gap lengths are independent contributions, except for a single
possible duplication at 156. Use these conclusions directly as
inputs to either Ledger.joint154 or Ledger.shared154. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section


open Multi SieveKit ShiftTransfer ShiftTest Benchmark

namespace Ledger

theorem blend (src : LocalScores) (no : ¬RecursWithin 154)
    {m p r D : ℕ} (pos : 0 < m) (le : 208 ≤ D) (first : Classes m p r) :
    Labels m p D (r + Mesh.need D - 1) :=
  combine pos (by omega) first (Mesh.observed src no pos le)

theorem bare73 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) : Labels m 73 1000000 14356 := by
  obtain ⟨k,hk⟩ := all_classes src no (by decide : Nat.Prime 73) le_rfl pos
  have f : Classes m 73 71 :=
    ⟨k,fun x hx => (show 71 ≤ (permitted 73).card by decide +kernel).trans
      (card_le_card (hk x hx).1)⟩
  have h := blend src no pos (by decide : 208 ≤ 1000000) f
  rwa [Mesh.million] at h

theorem joint73 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) : Labels m 2192190 1000000 15105 := by
  have f : Classes m 2192190 820 := JointCRT.fixed73 src no pos
  have h := blend src no pos (by decide : 208 ≤ 1000000) f
  rwa [Mesh.million] at h

theorem joint31 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) : Labels m 200560490130 1000000 16121 := by
  have f : Classes m 200560490130 1836 := JointCRT.fixed31 src no pos
  have h := blend src no pos (by decide : 208 ≤ 1000000) f
  rwa [Mesh.million] at h

theorem within_percent (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, 16121 ≤ (inWindow 100 x 1000000).card :=
  starts (joint31 src no (by decide))

theorem one_price {x : ℕ} {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%200560490130 = a)
    {M : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ M) (cap : ∀ n ∈ s, f n ≤ M)
    (enough : 16121 ≤ ((inWindow 1 x 1000000).image (label 200560490130)).card)
    (large : 3 ≤ x) (v : Table x) (top : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f ≤ M * (top.hi - v.twins.lo - 16120) := by
  have h := by_one_class (by decide : 156 ≤ 1000000) sub modulo nn cap enough large v top
  norm_num at h
  exact h

#print axioms joint31
#print axioms within_percent
#print axioms one_price

end Ledger

end
end PrimeWindows.Gap.Progression
