module
public import GapSmoothPairs

@[expose] public section


/-! Certificates for the indicated prime-factor cutoffs. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def set67 : Finset ℕ := [0,6,10,22,24,36,42,46,52,54,60,64,70,76,82,84,90,94,96,102,106,112,120,124,126,130,132,136,150,154,160,162,174,186].toFinset

theorem marks67 : Shape 67 186 set67 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks67

def set71 : Finset ℕ := [0,4,10,12,18,22,24,28,34,40,42,48,52,54,60,64,70,78,82,84,88,90,94,108,112,118,120,130,132,138,144,148,154,160].toFinset

theorem marks71 : Shape 71 160 set71 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks71

def set73 : Finset ℕ := [0,4,6,10,16,18,24,28,30,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,114,118,120,126,136,144,148,150,154,156].toFinset

theorem marks73 : Shape 73 156 set73 :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩



#print axioms marks73

end
end PrimeWindows.Gap.Progression.Smooth
