module
public import TableDigitLift

@[expose] public section


/-! Error transport for positive sums. These lemmas are uniform in the
number of terms. The depth bound concerns an expanded monomial. -/
namespace PrimeWindows.Gap.A20
open FiniteRows Recompute
noncomputable section
set_option maxHeartbeats 900000

structure Term where
  value : ℝ
  factors : List ℝ
  nonneg : 0 ≤ value
  count : factors.length ≤ 10^8
  small : ∀ d ∈ factors, 1-unitLoss ≤ d

def Term.rounded (t : Term) := t.value * t.factors.prod



structure Evaluation (a : Printed) where
  center : ℝ
  diff : |center-shown a.center| ≤ unit a.center
  site : List Term
  radial : List Term
  arithmetic : List Term
  first : (site.map Term.rounded).sum ≤ top a.site
  second : (radial.map Term.rounded).sum ≤ top a.radial
  third : (arithmetic.map Term.rounded).sum ≤ top a.arithmetic ∨
      (arithmetic.map Term.rounded).sum ≤ 8*top a.absolute/10^13
  value : ℝ
  eval : value ≤ center + (site.map Term.value).sum + (radial.map Term.value).sum +
    (arithmetic.map Term.value).sum + 1/10^100




end
end PrimeWindows.Gap.A20
