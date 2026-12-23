import LiftCalibrate

/-! A common scale for the two sieves and the all-factor test. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

def costAll (m : ℕ) := (11:ℝ) / capacity m
def costFixed (m : ℕ) :=
  4.04 * (2.719 / (2*((m:ℝ)+1)))^(m+1) / (2:ℝ)^tri m

theorem transfer {X d : ℕ} {c B : ℝ} (l : 0 < Drift.scale X) (p : 1 ≤ c)
    (h : Soft.mass (c/Drift.scale X) X ≤ B * forecast X) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    (miss (2*d+1) (1/(2*c)) * B)*forecast X := by
  have t : 0 < c := zero_lt_one.trans_le p
  have y : 1/(2*c) ≤ (1:ℝ)/2 := by field_simp;linarith
  have v := charge (by positivity) y (by positivity : 0 ≤ c/Drift.scale X) d X
  rw [show 1/(2*c) * (c/Drift.scale X) = ratioRate X by unfold ratioRate;field_simp] at v
  rw [mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Nat.cast_nonneg _)).trans h) (by unfold miss;positivity))

theorem all_orders : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    costAll (2*d+1) * forecast X := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 0),
    mass_relative zero_le_one (by norm_num : (0:ℝ)<0.01),eventually_gt_atTop 1] with X l g x
  intro d
  have z : 4.04 * exp 1 + 0.01 ≤ 11 := by linarith only [Real.exp_one_lt_d9]
  have e := transfer (d:=d) l le_rfl (g.trans (mul_le_mul_of_nonneg_right z (Moving.positive x).le))
  rw [mul_one,half,one_div,inv_mul_eq_div] at e
  simpa only [costAll,capacity,Nat.cast_pow,Nat.cast_ofNat] using e

theorem fixed_order (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    costFixed (2*d+1) * forecast X := by
  let m := 2*d+1
  let c := (m:ℝ)+1
  have p : 1 ≤ c := by unfold c;linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have s : exp c < 2.719^(m+1) := by
    rw [show c = ((m+1:ℕ):ℝ)*1 by simp [c],Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9]) (exp_pos 1).le (by omega)
  have b := mul_lt_mul_of_pos_left s (by norm_num : (0:ℝ)<4.04)
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 0),
    mass_relative (show 0 ≤ c by linarith) (sub_pos.mpr b)] with X l g
  rw [add_sub_cancel] at g
  refine (transfer (d:=d) l p g).trans_eq ?_
  unfold costFixed miss c m
  rw [div_pow,div_pow,one_pow]
  ring

def target (d : ℕ) := if d = 0 then (0.326:ℝ) else costFixed (2*d+1)

theorem for_worksheet (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤ target d * forecast X := by
  by_cases e : d = 0
  · subst d
    filter_upwards [directly] with X h
    rw [target,if_pos rfl,estimate,odd,original]
    norm_num [gain]
    unfold margin at h
    linarith only [h.1]
  simpa only [target,if_neg e] using fixed_order d

theorem strict_target {d : ℕ} {b : ℝ} (p : target d < b)
    (h : ∀ N : ℕ, ∃ X ≥ N, b * forecast X ≤ ((Soft.twins X).card:ℝ)) :
    arbitrarily (fun X => 0 < estimate (2*d+1) (ratioRate X) X) := by
  obtain ⟨k,f⟩ := eventually_atTop.mp (for_worksheet d)
  intro N
  obtain ⟨X,a,t⟩ := h (N+k+2)
  have y := mul_lt_mul_of_pos_right p (Moving.positive (show 1 < X by omega))
  exact ⟨X,by omega,by linarith only [t,y,f X (by omega)]⟩

#print axioms all_orders
#print axioms fixed_order
#print axioms for_worksheet
#print axioms strict_target
end
end GapTwo.Lift
