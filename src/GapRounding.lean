import GapMargin

/-! A separate variant uses the two outward rows in the proof of
Song and Yue 3.1079. The less precise variant remains available if
only the final analytic estimate is imported. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def finiteErrors : ℝ := 17.740 + 0.859 + 0.2725 + 12.865 + 0.123 + 0.2071
def tailErrors : ℝ := 0.001 + 0.110 + 0.510 + 1.43 + 0.031 + 0.000025

theorem round_cap {j : ℝ}
    (printed : 1000000*j ≤ 953429.466+1530.669+1.00001*finiteErrors +
      1.53+1.25*tailErrors) : j ≤ 0.954996334451916 := by
  unfold finiteErrors tailErrors at printed
  linarith only [printed]

set_option maxHeartbeats 900000 in
theorem retain_rounding {p d : ℝ} (h : MarginInputs p d)
    (tight : d ≤ 0.954996334451916 + 47.41397767397687*h.v +
      63.92829712585109*h.u + 48.67273075863209*h.f) :
    1.000018706*d < p := by
  have a : h.eV ≤ 0.000055472386 := by
    by_contra! b
    have m := mul_pos (sub_pos.mpr b) (show 0 < h.eV+0.000055472386 by linarith only [b])
    linarith only [h.ev,h.vc,m]
  have b : h.eU ≤ 0.000009405817 := by
    by_contra! b
    have m := mul_pos (sub_pos.mpr b) (show 0 < h.eU+0.000009405817 by linarith only [b])
    linarith only [h.eu,h.uc,m]
  linarith only [h.prime,tight,h.vc,h.uc,h.fc,a,b]

#print axioms round_cap
#print axioms retain_rounding
end
end PrimeWindows.Gap
