import SiftClasses
import CrossDigits

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def lowerBound (X : ℕ) := 0.343248 * forecast X - tax X
def oldBound (X : ℕ) := 0.343248 * forecast X - countAt X 1

theorem gain_identity (X : ℕ) : lowerBound X = oldBound X + gain X ∧ oldBound X ≤ lowerBound X := by
  have u : 0≤gain X := by unfold gain; positivity
  unfold lowerBound oldBound
  constructor <;> linarith only [partition X,u]

theorem real_bound : ∀ᶠ X : ℕ in atTop, lowerBound X ≤ (Soft.twins X).card := by
  filter_upwards [first] with X h
  rw [split] at h
  exact sub_le_iff_le_add.mpr h

theorem guaranteed (e : arbitrarily fun X => tax X < 0.343248 * forecast X) : Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp real_bound
  intro N
  obtain ⟨X,x,q⟩ := e (m+N)
  have v := (sub_pos.mpr q).trans_le (f X (by omega))
  obtain ⟨w,s⟩ := card_pos.mp (Nat.cast_pos.mp v)
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨w,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

theorem dominates {a z : ℝ} (p : 0 < a) (u : z < Composite.allowance a 0.343248) :
    ∀ᶠ X : ℕ in atTop,
    z*forecast X - 2*Drift.scale X/a*Composite.drop a X < max 0 (oldBound X) := by
  obtain ⟨b,c,h,f,v⟩ := Composite.usable p u
  filter_upwards [Composite.partners p h f,v,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X t r l x
  apply sub_lt_iff_lt_add.mpr
  exact Composite.algebra p l (Moving.positive x) (le_max_left _ _) (by
    rw [←sub_le_iff_le_add]
    exact le_max_right _ _) t r

theorem covers_old : ∀ᶠ X : ℕ in atTop, Composite.fromDrop X < max 0 (lowerBound X) ∧
    (0 ≤ Composite.fromDrop X → Composite.fromDrop X + gain X < lowerBound X) := by
  filter_upwards [dominates (by norm_num : (0:ℝ)<1/2) Composite.decimal.1] with X h
  rw [Composite.drop,show 2*Drift.scale X/(1/2) = 4*Drift.scale X by ring] at h
  have s : Composite.fromDrop X < max 0 (oldBound X) := by
    rw [Composite.fromDrop,Paired.gapAt,ratioRate,←div_div]
    exact h
  refine ⟨s.trans_le (max_le_max le_rfl (gain_identity X).2),?_⟩
  intro g
  rw [(gain_identity X).1]
  exact add_lt_add_left ((lt_max_iff.mp s).resolve_left g.not_gt) _

#print axioms gain_identity
#print axioms real_bound
#print axioms guaranteed
#print axioms dominates
#print axioms covers_old
end
end GapTwo.Sift
