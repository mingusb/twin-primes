import PairedDrop

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {d m : ℕ} {z C a v : ℝ}

theorem paid {L M u b : ℝ} (l : 0 < L) (q : 0 ≤ M) (h : z*u ≤ a*v)
    (e : 2*a*b ≤ C*u) :
    (z-C/L)*(u*(M/L)) + 2*(a/L)*(b*(M/L)) ≤ a/L*(v*M) := by
  have k := mul_le_mul_of_nonneg_right h l.le
  have y : (z*L-C)*u + 2*a*b ≤ a*v*L := by linarith only [k,e]
  have x := mul_le_mul_of_nonneg_right y q
  field_simp
  linarith only [x]

theorem drop_within (g : Plan (2*d+1) z C) (p : 0 < a)
    (h : z * Chen.term (2*d+1) a (2*d+1) ≤ a*v)
    (e : 2*a*frontier (2*d+1) a z ≤ C*Chen.term (2*d+1) a (2*d+1)) :
    ∀ᶠ X : ℕ in atTop, dropAt (sample X (model (2*d+1) z C X)) (2*d+1) (a/Drift.scale X)
       < v*forecast X := by
  let m := 2*d+1
  filter_upwards [valid g,under g p,portion_le (C:=C) m g.slope,
    goes.eventually (eventually_gt_atTop m),Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X B F G J l x
  let s := model m z C X
  have r : 0 < a/Drift.scale X := by positivity
  have o : omitted X s m (a/Drift.scale X) < frontier m a z * resolution X := by
    rw [omitted,empty_zero B.1,Nat.cast_zero,zero_sub]
    exact F
  have A := drop_bill d X s r.le
  rw [(lead_counts g.pos B.1 J).1] at A
  have t := mul_le_mul_of_nonneg_right G (charge_bounds r.le m (Nat.succ_pos m)).1
  rw [mul_assoc,value_at m l] at t
  refine lt_of_mul_lt_mul_left ?_ r.le
  refine (A.trans_lt (add_lt_add_of_le_of_lt t
    (mul_lt_mul_of_pos_left o (by positivity)))).trans_le ?_
  exact paid l (Moving.positive x).le h e

theorem lead_positive (p : 0 < a) (m : ℕ) : 0 < Chen.term m a m := by
  rw [leading_term]
  positivity

def splitAt (m : ℕ) (a v : ℝ) := min 0.34325 (a*v / Chen.term m a m)
def slackAt (m : ℕ) (a z : ℝ) := max 0 (2*a*frontier m a z / Chen.term m a m)

theorem least_price (m : ℕ) (p : 0 < a) (v : ℝ) :
    frontier m a (splitAt m a v) = 0.34325 * full m a + bonus m a v := by
  rw [frontier,bonus,splitAt,sub_mul,min_mul_of_nonneg _ _ (lead_positive p m).le,
    div_mul_cancel₀ _ (lead_positive p m).ne']
  rcases le_total (0.34325 * Chen.term m a m) (a*v) with b|b
  · rw [min_eq_left b,sub_self,max_eq_left (sub_nonpos.mpr b)]
  rw [min_eq_right b,max_eq_right (sub_nonneg.mpr b)]

#print axioms paid
#print axioms drop_within
#print axioms lead_positive
#print axioms least_price
end
end GapTwo.Paired
