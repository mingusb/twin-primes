module
public import GapSmoothPairs

@[expose] public section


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



#print axioms marks47

def set53 : Finset ℕ := [0,6,12,24,42,60,66,72,84,90,96,102,114,126,132,144,156,174,180,192,196,210,216,222,234,240,270,276,282,294,300,306,312,324].toFinset

theorem marks53 : Shape 53 324 set53 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks53

def set59 : Finset ℕ := [0,12,24,48,60,72,84,108,128,132,138,144,150,152,164,168,174,180,188,198,200,210,212,222,224,234,240,248,252,258,264,282,300,312].toFinset

theorem marks59 : Shape 59 312 set59 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks59

def set61 : Finset ℕ := [0,12,20,26,30,44,56,60,62,72,74,80,84,86,90,96,102,104,110,114,116,122,126,132,140,144,150,152,156,174,180,182,200,212].toFinset

theorem marks61 : Shape 61 212 set61 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks61

end
end PrimeWindows.Gap.Progression.Smooth
