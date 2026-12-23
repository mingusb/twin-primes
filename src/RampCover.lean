import RampCredit

/-! Aggregate the credit by the same adjacent partition certified for the unweighted reciprocal sum. The tail bound is exposed as an input. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

theorem span {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h) :
    a ≤ b := by
  induction e with
  | run _ _ => exact Nat.le_add_right _ _
  | join _ _ x y => exact x.trans y

theorem charged {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (data : Census (expand s)) (cut : b ≤ Y) :
    (credit s:ℝ) ≤ K*(paidSum b-paidSum a) := by
  induction e with
  | @run a w l h ns ok large =>
    have c := census_sum a w ns data
    have d := pack large (Nat.le_add_right a (w*ns.length))
    rw [c] at d
    exact (coupon_le large (Nat.le_add_right _ _) cut ns.sum).trans
      (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg K))
  | @join s t a b c l h x y left right ih it =>
    have r := ih (fun q w => data q (List.mem_append_left _ w)) ((span right).trans cut)
    have k := it (fun q w => data q (List.mem_append_right _ w)) cut
    rw [credit,Nat.cast_add]
    exact (add_le_add r k).trans_eq (by ring)

def finiteRemainder := partialSum Y - paidSum Y
def smoothPart := brun - finiteRemainder

theorem remainder19 {ys : Book} (e : SecondVerified ys)
    (data : Census (expand ys)) (prefixBound : interval19)
    (num : credit ys = 242481722673313550324993686) :
    finiteRemainder ≤ (1841559246861210770334526732244:ℝ) / 10^30 := by
  have c := charged e data (show 10^19 ≤ Y from le_rfl)
  rw [num] at c
  have g := prefix_nonneg (10^18)
  have upper := prefixBound.2
  unfold finiteRemainder Y
  norm_num [K] at c g upper ⊢
  linarith only [c,g,upper]

theorem conditional (finite : finiteRemainder ≤ (1841559246861210770334526732244:ℝ)/10^30)
    (external : smoothPart ≤ (2344526767:ℝ)/10^10) :
    brun < (2076012:ℝ)/10^6 := by
  unfold smoothPart at external
  norm_num at finite external ⊢
  linarith only [finite,external]

#print axioms remainder19
#print axioms conditional
end

end PrimeWindows.Brun
