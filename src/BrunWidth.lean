import BrunSources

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

theorem enclosure (p : interval19) :
    partialSum (10^19) ∈ Set.Icc left19 right19 := by
  unfold interval19 at p
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at p
  exact ⟨(div_le_iff₀' (by norm_num : (0:ℝ)<10^30)).mpr p.1,
    (le_div_iff₀' (by norm_num : (0:ℝ)<10^30)).mpr p.2⟩

theorem short_interval {xs ys : Book} (hx : FirstVerified xs) (hy : SecondVerified ys)
    (seed : Prefix17) (ms : Moments) (cx : Census (expand xs)) (cy : Census (expand ys)) :
    partialSum (10^19) ∈ Set.Icc left19 right19 ∧
    475.68*(right19-left19) < oldRight-oldLeft :=
  ⟨enclosure (from_sources hx hy seed ms cx cy),width_comparison.2.2.2.1⟩

#print axioms width_comparison
#print axioms short_interval
end
end PrimeWindows.Brun
