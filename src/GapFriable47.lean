import GapSmoothPairs

/-! Certificates for the indicated prime-factor cutoffs. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def set47 : Finset ℕ := [0,6,12,24,30,54,60,66,72,84,90,96,102,114,126,132,144,150,156,180,186,192,210,216,222,234,252,264,270,282,294,300,312,336].toFinset

theorem marks47 : Shape 47 336 set47 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs47 (h : DHL 34) : ∃ d ≤ 336, Regular 47 d ∧ Pair d :=
  pairs h ⟨_,marks47⟩

theorem consecutive47 (h : LocalScores) : ∃ d ≤ 336, Regular 47 d ∧ OftenGap d :=
  consecutive h ⟨_,marks47⟩

#print axioms marks47
#print axioms pairs47
#print axioms consecutive47

def set53 : Finset ℕ := [0,6,12,24,42,60,66,72,84,90,96,102,114,126,132,144,156,174,180,192,196,210,216,222,234,240,270,276,282,294,300,306,312,324].toFinset

theorem marks53 : Shape 53 324 set53 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs53 (h : DHL 34) : ∃ d ≤ 324, Regular 53 d ∧ Pair d :=
  pairs h ⟨_,marks53⟩

theorem consecutive53 (h : LocalScores) : ∃ d ≤ 324, Regular 53 d ∧ OftenGap d :=
  consecutive h ⟨_,marks53⟩

#print axioms marks53
#print axioms pairs53
#print axioms consecutive53

def set59 : Finset ℕ := [0,12,24,48,60,72,84,108,128,132,138,144,150,152,164,168,174,180,188,198,200,210,212,222,224,234,240,248,252,258,264,282,300,312].toFinset

theorem marks59 : Shape 59 312 set59 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs59 (h : DHL 34) : ∃ d ≤ 312, Regular 59 d ∧ Pair d :=
  pairs h ⟨_,marks59⟩

theorem consecutive59 (h : LocalScores) : ∃ d ≤ 312, Regular 59 d ∧ OftenGap d :=
  consecutive h ⟨_,marks59⟩

#print axioms marks59
#print axioms pairs59
#print axioms consecutive59

def set61 : Finset ℕ := [0,12,20,26,30,44,56,60,62,72,74,80,84,86,90,96,102,104,110,114,116,122,126,132,140,144,150,152,156,174,180,182,200,212].toFinset

theorem marks61 : Shape 61 212 set61 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs61 (h : DHL 34) : ∃ d ≤ 212, Regular 61 d ∧ Pair d :=
  pairs h ⟨_,marks61⟩

theorem consecutive61 (h : LocalScores) : ∃ d ≤ 212, Regular 61 d ∧ OftenGap d :=
  consecutive h ⟨_,marks61⟩

#print axioms marks61
#print axioms pairs61
#print axioms consecutive61

end
end PrimeWindows.Gap.Progression.Smooth
