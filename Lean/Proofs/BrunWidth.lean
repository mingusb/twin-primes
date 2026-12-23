module
public import BrunSources

@[expose] public section


/-! Compare two enclosures of the same finite sum, including both
members of every twin pair through 10^19. Sergaev's endpoints are the
two printed numbers (Zenodo 24434237). His proof is not needed for
our enclosure. Our stronger data requirements remain explicit. -/
namespace PrimeWindows.Brun
open checks
noncomputable section

def left19 : ℝ := 1841801697048966723398140312167 / 10^30
def right19 : ℝ := 1841801728583884083884851725930 / 10^30
def oldLeft : ℝ := 184179421208934 / 10^14
def oldRight : ℝ := 184180921261947 / 10^14

set_option maxRecDepth 5000
theorem width_comparison :
    oldLeft < left19 ∧ right19 < oldRight ∧
    right19-left19 = 31534917360486711413763/10^30 ∧
    475.68*(right19-left19) < oldRight-oldLeft ∧
    oldRight-oldLeft < 475.681*(right19-left19) ∧
    0.00000748403558 < oldRight-right19 := by
  norm_num [left19,right19,oldLeft,oldRight]



#print axioms width_comparison
end
end PrimeWindows.Brun
