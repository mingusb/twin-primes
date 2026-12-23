module
public import SwitchRisk

@[expose] public section


namespace GapTwo.Switch
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable section

def controlled (s : Packet.Family) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X, Thin.density (panel (base X) m) 0 ≤ 3 * Barrier.W (z X)

theorem coeff_le : Thin.C * Barrier.K ≤ 1.01 * (2*c₂) := by
  have e : exp (-eulerMascheroniConstant) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [Real.one_half_lt_eulerMascheroniConstant])
  have b := mul_le_mul_of_nonneg_left e positive_c₂.le
  rw [Thin.C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3),Barrier.K]
  have u : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [b,positive_c₂,congrArg (fun x : ℝ => c₂*x) u]

theorem ztop : Tendsto z atTop atTop := tendsto_power (by norm_num : (0:ℝ)<0.2)

theorem price {s : Packet.Family} (a : controlled s) : ∀ᶠ X : ℕ in atTop,
    credit s X (Thin.level (z X)) (base X) ≤ 16 * (2*c₂) / log X * Packet.products X s := by
  obtain ⟨z₀,w⟩ := estimate
  have cp := Thin.kpos
  have c := Thin.Cpos
  have v := (Barrier.W_limit.comp ztop).eventually
    (gt_mem_nhds (show Barrier.K < 1.01*Barrier.K by linarith))
  filter_upwards [a,ztop.eventually (eventually_ge_atTop z₀),
    ztop.eventually (eventually_ge_atTop 2),v,eventually_gt_atTop 1] with X t l y b x
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  change Barrier.W (z X) * log ((X:ℝ)^(0.2:ℝ)) < 1.01*Barrier.K at b
  rw [Real.log_rpow p] at b
  have q : Thin.C * (3 * Barrier.W (z X)) ≤ 16 * (2*c₂) / log X := by
    rw [le_div_iff₀ h]
    linarith only [mul_lt_mul_of_pos_left b c,coeff_le,positive_c₂]
  rw [credit,Packet.products,Finset.mul_sum]
  apply sum_le_sum
  intro m i
  have e := w (z X) l y (panel (base X) m) (filter_subset _ _)
  exact mul_le_mul_of_nonneg_right
    (e.trans ((mul_le_mul_of_nonneg_left (t m i) c.le).trans q)) (Nat.cast_nonneg _)

theorem combine {s A : Packet.Family} (h : prepared s) (a : controlled s)
    (j : Packet.covered A s) :
    ∀ᶠ X : ℕ in atTop, ((A X).card:ℝ) ≤
      16 * (2*c₂) / log X * Packet.products X s + forecast X := by
  filter_upwards [price a,h,j,centered zero_lt_one h (by norm_num : (0:ℝ)<0.05) (by norm_num),
    available h 2,pay s,ztop.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2]
    with X a0 u i r e b v x
  have m : ∀ m ∈ s X, 0 < m := fun m t => (u m t).1
  have o : ∀ m ∈ s X, bot X m ≤ top X m := fun _ t => (endpoints x (m _ t) (e _ t)).2.1
  have y : 0 ≤ z X := by linarith
  have w : z X ≤ X := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have g : z X < (Thin.level (z X):ℝ) := by
    refine lt_of_le_of_lt (show z X ≤ (z X)^2 by nlinarith) ?_
    unfold Thin.level
    push_cast
    exact Nat.lt_floor_add_one _
  have d : 1 < Thin.level (z X) := by exact_mod_cast (show (1:ℝ) < Thin.level (z X) by linarith)
  have t := majorize (Thin.good y) d
    (fun _ q => Nat.cast_lt.mp (((Barrier.head_iff y).mp q).2.1.trans_lt g))
    (fun _ q => Nat.cast_le.mp (((Barrier.head_iff y).mp q).2.1.trans w)) i.1 m i.2
  rw [exchange (Thin.good y) m o] at t
  rw [one_mul] at r
  exact t.trans (add_le_add a0 (b.trans r))

#print axioms combine
end
end GapTwo.Switch
