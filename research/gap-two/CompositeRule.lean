import CompositeJoin

namespace GapTwo.Composite
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem force {a q z : ℝ} (p : 0 < a) (u : z < allowance a q) :
    ∀ᶠ X : ℕ in atTop, q*forecast X ≤ ((duo 0 X).card:ℝ) →
    z*forecast X < (Soft.twins X).card + 2*Drift.scale X/a*drop a X := by
  obtain ⟨b,c,h,f,v⟩ := usable p u
  filter_upwards [partners p h f,v,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X t r l x
  intro w
  rw [two_bins,bin_zero,Nat.cast_add] at w
  exact algebra p l (Moving.positive x) (by positivity) w t r

theorem closed (a q : ℝ) (p : 0 < a) :
    allowance a q = q + 0.34325*(2*exp a - exp (a/2) - 1) := by
  rw [allowance,full,leading_term,generator,generator,generator,generator]
  norm_num [tri]
  field_simp
  ring

theorem decimal :
    0.691103428057 < allowance (1/2) 0.343248 ∧ allowance (1/2) 0.343248 < 0.691103428058 := by
  have p : (0:ℝ) < 1/2 := by norm_num
  have a := below_full p 0 12
  have b := below_full p 1 11
  have c := upper_full p 0 12 (by norm_num)
  have d := upper_full p 1 11 (by norm_num)
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at a b c d
  rw [allowance,coefficient,first_credit]
  constructor <;> linarith only [a,b,c,d]

def fromDrop (X : ℕ) := 0.691103428057*forecast X - 4*Drift.scale X*gapAt X

theorem drop_count :
    ∀ᶠ X : ℕ in atTop, fromDrop X < (Soft.twins X).card := by
  filter_upwards [force (by norm_num : (0:ℝ) < 1/2) decimal.1,Chen.chen] with X h w
  specialize h w
  rw [fromDrop,gapAt,ratioRate,←div_div,sub_lt_iff_lt_add]
  rw [Composite.drop,show 2*Drift.scale X/(1/2) = 4*Drift.scale X by ring] at h
  exact h

theorem three :
    ∀ᶠ X : ℕ in atTop, max (bestLower X) (fromDrop X) < (Soft.twins X).card := by
  filter_upwards [safe,drop_count] with X u v
  exact max_lt u v

theorem composite_criterion (e : arbitrarily fun X =>
    gapAt X ≤ 0.17277585701425 * resolution X) : Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp (drop_count.and (Drift.scale_limit.eventually
    (eventually_gt_atTop 0)))
  intro N
  obtain ⟨X,x,q⟩ := e (m+N)
  obtain ⟨h,l⟩ := f X (by omega)
  have g := mul_le_mul_of_nonneg_left q (show 0 ≤ 4*Drift.scale X by positivity)
  rw [fromDrop] at h
  rw [show 4*Drift.scale X*(0.17277585701425 * resolution X) = 0.691103428057*forecast X by
    unfold resolution; field_simp; ring] at g
  have w : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp ((sub_nonneg.mpr g).trans_lt h)
  obtain ⟨p,s⟩ := card_pos.mp w
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,t⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,t,j⟩

#print axioms force
#print axioms closed
#print axioms decimal
#print axioms drop_count
#print axioms three
#print axioms composite_criterion
end
end GapTwo.Composite
