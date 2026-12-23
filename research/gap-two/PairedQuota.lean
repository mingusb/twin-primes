import PairedSplit

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem fits (m : ℕ) {z C : ℝ} (p : 0 < z) (u : z ≤ 0.34325) (q : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop,
    portion m X z C + portion m X (0.34325-z) 0 ≤ request X m := by
  filter_upwards [large_unit m, portion_le (C:=C) m p,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h e t
  have b := remaining m X u (t.le.trans h)
  have j := Nat.le_ceil (Profile.target X m)
  rw [target_units] at j
  have a := mul_nonneg (div_nonneg q t.le) (t.le.trans h)
  rw [request,target_units,←Nat.cast_le (α:=ℝ),Nat.cast_add]
  linarith only [a,e,b,j]

theorem covers (m : ℕ) {z C c : ℝ} (p : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop, c * unitAt m X ≤
    (portion m X z C : ℝ) + (portion m X (0.34325-z) 0:ℝ) := by
  let y := (0.34325-c)/2
  have a := portion_ge (C:=C) m (by unfold y; linarith : z-y < z)
  have b := portion_ge (C:=0) m (by unfold y; linarith : (0.34325-z)-y < 0.34325-z)
  filter_upwards [a,b] with X u v
  refine le_trans ?_ (add_le_add u v)
  unfold y
  exact le_of_eq (by ring)

theorem previous (k : ℕ) {z C : ℝ} (p : 0 < z) :
    ∀ᶠ X : ℕ in atTop, request X k ≤ portion (k+1) X z C := by
  filter_upwards [portion_ge (C:=C) (k+1) (by linarith : z/2 < z),
    Drift.scale_limit.eventually (eventually_ge_atTop (0.34325*((k+1:ℕ):ℝ)/(z/2))),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),large_unit (k+1)]
    with X h g t w
  rw [request,Nat.ceil_le]
  refine le_trans ?_ h
  apply le_of_mul_le_mul_right _ t
  rw [target_step,target_units]
  rw [div_le_iff₀ (by positivity : 0 < z/2)] at g
  have a := mul_le_mul_of_nonneg_right g (t.le.trans w)
  linarith only [a]

/-- Replace the two groups at m-1 and m. Every group k now goes
into column k+1. The group at m-1 also covers the previous demand. -/
def pieces (m X : ℕ) (z C : ℝ) (k : ℕ) :=
  if k+1=m then portion m X z C else
    if k=m then portion m X (0.34325-z) 0 else trimmed X m k

theorem total {m X : ℕ} {z C : ℝ} (s : m < depth X) (hm : 0 < m)
    (e : portion m X z C + portion m X (0.34325-z) 0 ≤ request X m) :
    ∑ k ∈ range (depth X), pieces m X z C k ≤ ∑ k ∈ range (depth X), request X k := by
  let S := range (depth X)
  have a : m ∈ S := mem_range.mpr s
  have b : m-1 ∈ S.erase m := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  rw [←add_sum_erase _ _ a,←add_sum_erase _ (request X) a,
    ←add_sum_erase _ _ b,←add_sum_erase _ (request X) b,←add_assoc,←add_assoc]
  refine Nat.add_le_add ?_ (sum_le_sum ?_)
  · simp only [pieces,if_neg (by omega : m+1 ≠ m), if_true,
      if_pos (by omega : m-1+1=m)]
    omega
  intro k v
  obtain ⟨d,u⟩ := mem_erase.mp v
  have q := (mem_erase.mp u).1
  rw [pieces,if_neg (by omega : k+1 ≠ m),if_neg q]
  exact smaller X m k

#print axioms fits
#print axioms covers
#print axioms previous
#print axioms total
end
end GapTwo.Paired
