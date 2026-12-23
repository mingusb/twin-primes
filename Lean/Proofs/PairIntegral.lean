module
public import PairBand

@[expose] public section


/-! The exact new integral in Ibarra (9.4) on the rectangle that
Section 10.1 leaves out. The constant lower bound suffices. -/
namespace PrimeWindows.PairBand
open MeasureTheory Set
noncomputable section

def region := Icc (0.24589:ℝ) 0.264 ×ˢ Icc (0.12313:ℝ) 0.163
def integrand (x : ℝ × ℝ) := 0.0175 / (x.1*x.2*(R x.1-x.2))
def saving := ∫ x in region, integrand x ∂(volume.prod volume)


end
end PrimeWindows.PairBand
