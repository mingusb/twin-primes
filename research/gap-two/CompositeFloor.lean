import CompositeSheet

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

theorem no_free_drop {a b c z : ℝ} (p : 0 < a) (u : b < 0.34325*full 0 a)
    (v : c < 0.34325*generator 1 a) (y : 2*z < b+c) :
    ∀ᶠ X : ℕ in atTop, z*resolution X < drop a X := by
  have s := (tendsto_const_nhds (x:=a)).div_atTop Drift.scale_limit
  have h := ((s.const_add 1).mul (s.const_add 2)).mul_const z
  have w := ((s.const_add 1).mul_const c).const_add b
  filter_upwards [h.eventually_lt w (by linarith only [y]),partners p u v,
    long.eventually (eventually_gt_atTop 0),Drift.scale_limit.eventually (eventually_gt_atTop 0)]
    with X H K R L
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (1+a/Drift.scale X)*(2+a/Drift.scale X))
  have g := mul_lt_mul_of_pos_right H R
  linarith only [g,K,show 0 ≤ a/Drift.scale X * countAt X 1 by positivity]

theorem floor_limit {a z : ℝ} (p : 0 < a) (k : 2*z < 0.34325*full 0 a + 0.34325*generator 1 a) :
    ∀ᶠ X : ℕ in atTop, z*resolution X < drop a X := by
  let δ := (0.34325*full 0 a + 0.34325*generator 1 a - 2*z)/3
  have g : 0 < δ := by unfold δ;linarith
  exact no_free_drop p (sub_lt_self _ g) (sub_lt_self _ g) (by unfold δ;linarith)

theorem sheet_floor (n : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ X : ℕ in atTop, (lower a 0 n * a / 2)*resolution X < drop a X := by
  apply floor_limit p
  have h := inside n p 0
  rw [allowance,zero_add,lt_div_iff₀ p] at h
  linarith only [h]

theorem floor_decimal :
    ∀ᶠ X : ℕ in atTop, 0.08696385701425 * resolution X < gapAt X := by
  have k := decimal.1
  rw [allowance] at k
  filter_upwards [floor_limit (z:=0.08696385701425) (by norm_num : (0:ℝ)<1/2)
    (by linarith only [k])] with X h
  rwa [gapAt,ratioRate,←div_div]

theorem compatible (e : arbitrarily fun X => gapAt X ≤ 0.17277585701425 * resolution X) :
    arbitrarily fun X => 0.08696385701425 * resolution X < gapAt X ∧
    gapAt X ≤ 0.17277585701425 * resolution X ∧ 0 < (Soft.twins X).card := by
  obtain ⟨m,f⟩ := eventually_atTop.mp ((drop_count.and floor_decimal).and
    (Drift.scale_limit.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨X,x,q⟩ := e (m+N)
  obtain ⟨⟨h,k⟩,l⟩ := f X (by omega)
  have g := mul_le_mul_of_nonneg_left q (show 0 ≤ 4*Drift.scale X by positivity)
  rw [fromDrop] at h
  rw [show 4*Drift.scale X*(0.17277585701425 * resolution X) = 0.691103428057*forecast X by
    unfold resolution; field_simp; ring] at g
  exact ⟨X,by omega,k,q,(Nat.cast_pos (α:=ℝ)).mp ((sub_nonneg.mpr g).trans_lt h)⟩

#print axioms no_free_drop
#print axioms floor_limit
#print axioms sheet_floor
#print axioms floor_decimal
#print axioms compatible
end
end GapTwo.Composite
