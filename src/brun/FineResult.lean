import FineCover
import FineTotal
import BrunResult

/-! Assemble the measured finite input and an independently supplied
smooth tail estimate. The integer credit can only improve with a
larger certified overlap. -/
namespace PrimeWindows.Brun
open Table19 checks
noncomputable section

theorem remainder_credit {ys : Book} (e : SecondVerified ys)
    (data : Census (expand ys)) (prefixBound : interval19) :
    finiteRemainder ≤ ((1841801728583884083884851725930:ℝ)-reprice ys) / 10^30 := by
  have c := fine_paid e data (show 10^19 ≤ Y from le_rfl)
  have g := prefix_nonneg (10^18)
  have upper := prefixBound.2
  unfold finiteRemainder Y
  norm_num [K] at c g upper ⊢
  linarith only [c,g,upper]

theorem refined_finite (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    finiteRemainder ≤ (1841558968432889135581357196149:ℝ)/10^30 := by
  have t := remainder_credit okFull1 y (measured19 p m x y)
  rw [fineFull1] at t
  norm_num at t ⊢
  exact t

theorem with_tail (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1))
    {r : ℝ} (tail : (∑' n, paidTerm n) ≤ r) :
    brun ≤ (1841558968432889135581357196149:ℝ)/10^30 + r := by
  rw [smooth_sum.tsum_eq] at tail
  unfold smoothPart at tail
  linarith only [tail,refined_finite p m x y]

theorem refined_upper (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1))
    (tail : TailInput) : brun < (20760116452:ℝ)/10^10 := by
  have t := with_tail p m x y tail
  exact t.trans_lt (by norm_num)

/-- Numeric target for a second, smaller analytic tail estimate.
Meeting it requires a proof of the premise for the same paidTerm. -/
theorem smaller_tail (p : Prefix17) (m : Moments)
    (x : Census (expand dFull0)) (y : Census (expand dFull1))
    (tail : (∑' n, paidTerm n) ≤ (2344509868:ℝ)/10^10) :
    brun < (20760099553:ℝ)/10^10 := by
  exact (with_tail p m x y tail).trans_lt (by norm_num)

#print axioms refined_finite
#print axioms refined_upper
#print axioms smaller_tail
end
end PrimeWindows.Brun
