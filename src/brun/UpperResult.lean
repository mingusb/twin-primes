import BrunResult
import RampTail
import TableCredit

/-! The tail estimate is a separate, explicit analytic hypothesis.
All arithmetic before that step uses only the measured data. -/
namespace PrimeWindows.Brun
open Table19

theorem finite19 (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    finiteRemainder ≤ (1841559246861210770334526732244:ℝ)/10^30 :=
  remainder19 (ys := dFull1) okFull1 y (measured19 p m x y) payFull1

theorem upper19 (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1))
    (tail : TailInput) : brun < (2076012:ℝ)/10^6 :=
  combine_upper (ys := dFull1) okFull1 y (measured19 p m x y) payFull1 tail

#print axioms finite19
#print axioms upper19
end PrimeWindows.Brun
