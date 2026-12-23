module
public import GapTag73
public import GapBlockCount
public import GapLedger154

@[expose] public section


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



#print axioms joint31

end Ledger

end
end PrimeWindows.Gap.Progression
