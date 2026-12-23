import GapSmoothPairs

/-! Certificates for the indicated prime-factor cutoffs. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def set31 : Finset ℕ := [0,360,720,900,1080,1200,1260,1320,1350,1440,1500,1530,1560,1620,1680,1710,1728,1740,1860,1872,1890,1920,1980,2040,2070,2100,2160,2250,2280,2340,2400,2520,2700,2880].toFinset

theorem marks31 : Shape 31 2880 set31 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs31 (h : DHL 34) : ∃ d ≤ 2880, Regular 31 d ∧ Pair d :=
  pairs h ⟨_,marks31⟩

theorem consecutive31 (h : LocalScores) : ∃ d ≤ 2880, Regular 31 d ∧ OftenGap d :=
  consecutive h ⟨_,marks31⟩

#print axioms marks31
#print axioms pairs31
#print axioms consecutive31

def set37 : Finset ℕ := [0,120,240,300,360,400,420,450,456,480,510,520,528,540,552,570,576,580,630,640,648,660,672,690,720,750,760,780,840,900,960,1080,1200,1320].toFinset

theorem marks37 : Shape 37 1320 set37 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs37 (h : DHL 34) : ∃ d ≤ 1320, Regular 37 d ∧ Pair d :=
  pairs h ⟨_,marks37⟩

theorem consecutive37 (h : LocalScores) : ∃ d ≤ 1320, Regular 37 d ∧ OftenGap d :=
  consecutive h ⟨_,marks37⟩

#print axioms marks37
#print axioms pairs37
#print axioms consecutive37

def set41 : Finset ℕ := [0,120,240,300,360,420,450,456,480,510,520,528,540,570,576,580,624,630,640,648,660,690,696,720,744,750,760,780,840,870,900,960,1080,1200].toFinset

theorem marks41 : Shape 41 1200 set41 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs41 (h : DHL 34) : ∃ d ≤ 1200, Regular 41 d ∧ Pair d :=
  pairs h ⟨_,marks41⟩

theorem consecutive41 (h : LocalScores) : ∃ d ≤ 1200, Regular 41 d ∧ OftenGap d :=
  consecutive h ⟨_,marks41⟩

#print axioms marks41
#print axioms pairs41
#print axioms consecutive41

def set43 : Finset ℕ := [0,24,36,48,60,78,84,108,114,120,126,144,150,156,160,168,186,198,204,210,216,234,240,246,258,270,276,288,300,324,336,384,420,456].toFinset

theorem marks43 : Shape 43 456 set43 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem pairs43 (h : DHL 34) : ∃ d ≤ 456, Regular 43 d ∧ Pair d :=
  pairs h ⟨_,marks43⟩

theorem consecutive43 (h : LocalScores) : ∃ d ≤ 456, Regular 43 d ∧ OftenGap d :=
  consecutive h ⟨_,marks43⟩

#print axioms marks43
#print axioms pairs43
#print axioms consecutive43

end
end PrimeWindows.Gap.Progression.Smooth
