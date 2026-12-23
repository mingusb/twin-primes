module
public import SieveSavings

@[expose] public section


/-! A direct four-fold Heath-Brown split for the singleton level in
Zhu, Lemma 6.1. All quantities are exponents to base x. All comparison
statements here are uniform on the entire stated interval in t. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section


structure Range (t ε : ℝ) : Prop where
  positive : 0 < ε
  lower : 2/7 ≤ t
  upper : t ≤ 3/10-ε

variable {t ε : ℝ}








end
end PrimeWindows.FixedShift
