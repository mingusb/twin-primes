import CrossOrders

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

/-- A single finite count table used against every row, including equality. -/
structure PlanAt where
  m : ℕ
  z : ℝ
  C : ℝ
  y : ℝ
  pos : 0 < m
  part : 0 < z
  small : z ≤ 0.34325
  slack : 0 < C
  amount : 0 ≤ y

namespace PlanAt
variable (P : PlanAt)

def g (X : ℕ) := 1 - P.C/Drift.scale X
def cut (X k : ℕ) (v : ℝ) := ⌊P.g X * v * unitAt k X⌋₊
def count (X k : ℕ) :=
  if k+1=P.m then P.cut X P.m P.z else
    if k=P.m then P.cut X P.m (0.34325-P.z) else P.cut X k 0.34325

def stock (X : ℕ) : ℕ → ℕ
  | 0 => ⌊P.y*resolution X⌋₊
  | k+1 => P.count X k

theorem left (X k : ℕ) (v : ℝ) : P.cut X k v = portion k X v (P.C*v) := by
  unfold cut g portion
  rw [show (1-P.C/Drift.scale X)*v = v-P.C*v/Drift.scale X by ring]

theorem scale_ok : ∀ᶠ X : ℕ in atTop, 0 < P.g X ∧ P.g X ≤ 1 := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop P.C)] with X h
  have e := P.slack.trans h
  exact ⟨sub_pos.mpr ((div_lt_one e).mpr h),sub_le_self _ (div_pos P.slack e).le⟩

theorem units {X : ℕ} (x : 1<X) (l : 0<Drift.scale X) (k : ℕ) : 0 ≤ unitAt k X := by
  have h := Moving.positive x
  unfold unitAt
  positivity

theorem limited {X : ℕ} (x : 1<X) (l : 0<Drift.scale X)
    (u : 0 < P.g X) (k : ℕ) {v : ℝ} (t : 0 ≤ v) :
    (P.cut X k v:ℝ) ≤ P.g X * v * unitAt k X :=
  Nat.floor_le (mul_nonneg (mul_nonneg u.le t) (units x l _))

theorem ordinary {X : ℕ} (x : 1<X) (l : 0<Drift.scale X)
    (u : 0 < P.g X ∧ P.g X ≤ 1) (k : ℕ) :
    P.cut X k 0.34325 ≤ request X k := by
  apply (Nat.cast_le (α:=ℝ)).mp
  refine (P.limited x l u.1 k (by norm_num : (0:ℝ) ≤ 0.34325)).trans (le_trans ?_ (Nat.le_ceil _))
  rw [target_units, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (units x l _)) u.2

theorem split {X : ℕ} (x : 1<X) (l : 0<Drift.scale X)
    (u : 0 < P.g X ∧ P.g X ≤ 1) :
    P.cut X P.m P.z + P.cut X P.m (0.34325-P.z) ≤ request X P.m := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add]
  have e := add_le_add (P.limited x l u.1 P.m P.part.le)
    (P.limited x l u.1 P.m (sub_nonneg.mpr P.small))
  rw [←add_mul,←mul_add,add_sub_cancel, mul_assoc] at e
  refine e.trans (le_trans ?_ (Nat.le_ceil _))
  rw [target_units]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (units x l _)) u.2

theorem room (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ⌊P.y*resolution X⌋₊ ≤ request X k := by
  filter_upwards [ample (a:=P.y) (by norm_num : (0:ℝ)<0.34325),
    ordered 0,Drift.scale_limit.eventually (eventually_ge_atTop (k.factorial:ℝ)),
    Drift.scale_limit.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1,
    long.eventually (eventually_ge_atTop 0)] with X h _ v l x q
  apply (Nat.cast_le (α:=ℝ)).mp
  refine (Nat.floor_le (mul_nonneg P.amount q)).trans
    (h.le.trans (le_trans ?_ (Nat.le_ceil _)))
  rw [target_units]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [unitAt, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Moving.positive x).le
  rcases k with _|k
  · norm_num
  exact v.trans (le_self_pow₀ l (by omega))

end PlanAt

#print axioms PlanAt.left
#print axioms PlanAt.scale_ok
#print axioms PlanAt.ordinary
#print axioms PlanAt.split
#print axioms PlanAt.room
end
end GapTwo.Cross
