import CrossValid

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

namespace PlanAt
variable (P : PlanAt)

def zAt (j : ℕ) := if j=P.m then P.z else 0
def price (j : ℕ) (a : ℝ) := frontier j a (P.zAt j)

theorem range_z (j : ℕ) : P.zAt j ≤ 0.34325 := by
  unfold zAt
  split
  · exact P.small
  norm_num

theorem price_pos {a : ℝ} (p : 0<a) (j : ℕ) : 0 < P.price j a := by
  have l := (account_nonneg j 0 p.le).trans_lt (below_full p j 0)
  exact add_pos_of_pos_of_nonneg (by positivity : 0 < 0.34325*full j a)
    (mul_nonneg (sub_nonneg.mpr (P.range_z _)) (lead_positive p _).le)

theorem per_term {j X : ℕ} (h : P.m ≤ j) (x : 1<X) (l : 0<Drift.scale X)
    (u : 0<P.g X) {a : ℝ} (p : 0<a) (k : ℕ) :
    (P.count X k:ℝ)*charge j (a/Drift.scale X) (k+1) ≤
    P.g X * (target X k * charge j (a/Drift.scale X) (assign j k)) +
    if k=j then P.g X * (0.34325-P.zAt j) * (Chen.term j a j * resolution X) else 0 := by
  have o := P.pos.trans_le h
  have t := (charge_bounds (by positivity : 0 ≤ a/Drift.scale X) j (Nat.succ_pos k)).1
  rcases lt_trichotomy k j with b|b|b
  · rw [if_neg b.ne,early_free o b.le,charge,zero_after (Nat.succ_pos k) b]
    simp
  · subst k
    rw [if_pos rfl,early_free o le_rfl,mul_zero,mul_zero,zero_add,←value_at j l,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ t
    have e : P.count X j=P.cut X j (0.34325-P.zAt j) := by
      rw [count,if_neg (by omega : j+1≠P.m),zAt]
      split
      next v => rw [v]
      next => rw [sub_zero]
    rw [e]
    exact P.limited x l u j (sub_nonneg.mpr (P.range_z _))
  rw [if_neg b.ne',add_zero,assign,if_neg b.ne',count,
      if_neg (by omega : k+1≠P.m),if_neg (by omega : k≠P.m),
      target_units,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.limited x l u k (by norm_num)) t

theorem cost {j X : ℕ} (h : P.m ≤ j) (x : 1<X) (l : 0<Drift.scale X)
    (u : 0<P.g X) {a : ℝ} (p : 0<a) (v : j < depth X) :
    ∑ k ∈ range (depth X), (P.count X k:ℝ)*charge j (a/Drift.scale X) (k+1) ≤
      P.g X * (P.price j a * resolution X) := by
  let n := depth X - (j+1)
  have e := exact_payment (n:=n) (t:=a) l (P.pos.trans_le h)
  rw [show j+1+n=depth X by unfold n;omega] at e
  refine (sum_le_sum (s:=range (depth X)) (fun k _ => P.per_term h x l u p k)).trans ?_
  rw [sum_add_distrib,←mul_sum,e,sum_ite_eq',if_pos (mem_range.mpr v)]
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (below_full p j n).le (by norm_num : (0:ℝ) ≤ 0.34325))
    (div_nonneg (Moving.positive x).le l.le)) u.le
  unfold price Paired.frontier resolution
  linarith only [g]

end PlanAt

#print axioms PlanAt.range_z
#print axioms PlanAt.price_pos
#print axioms PlanAt.per_term
#print axioms PlanAt.cost
end
end GapTwo.Cross
