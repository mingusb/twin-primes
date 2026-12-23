module
public import ChenProducts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-! Certify the lower approximation to a drop in the normalized upper
linear sieve function. We use its elementary formula through 3, its
differential equation up to 7/2 and monotonicity beyond. -/
namespace Calculator.ChenBridge.Decay
open Set Products
noncomputable section

structure Law (F : ℝ → ℝ) : Prop where
  decreasing : AntitoneOn F (Ici 1)
  first : ∀ x ∈ Icc (1:ℝ) 3, F x = 2/x
  continuous : ContinuousOn F (Icc (3:ℝ) (7/2))
  next : ∀ x ∈ Ioo (3:ℝ) (7/2),
    HasDerivAt F ((2*Real.log (x-2)/(x-1)-F x)/x) x

variable {F : ℝ → ℝ}













end
end Calculator.ChenBridge.Decay
