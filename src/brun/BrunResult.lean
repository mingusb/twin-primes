import BrunSources
import Table19

/-! Generated evidence meets the analysis. No assumed bill totals,
sieve estimates, or interval boundaries occur in the four inputs. -/
namespace PrimeWindows.Brun
open Table19

theorem measured19 (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) : interval19 :=
  from_sources (xs := dFull0) (ys := dFull1) okFull0 okFull1 p m x y

theorem lower19 (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    (184180169704896:ℝ)/10^14 < brun :=
  exceeds (measured19 p m x y)

#print axioms measured19
#print axioms lower19
end PrimeWindows.Brun
