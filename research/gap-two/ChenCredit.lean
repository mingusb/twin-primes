import ChenSlices

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
noncomputable section

def density (X m : ℕ) := Thin.C * Thin.density (Switch.panel (panel X) m) 0

theorem nonnegative (X m : ℕ) : 0 ≤ density X m := by
  apply mul_nonneg Thin.Cpos.le
  let P := Switch.panel (panel X) m
  change 0 ≤ Thin.density P 0
  rw [show Thin.density P 0 = Barrier.V P by simp [Thin.density,Thin.unit,Barrier.V]]
  exact (cost_pos ((Thin.good (show 0 ≤ z X by unfold z; positivity)).sub (filter_subset _ _))).le

theorem price_tight : Thin.C * Barrier.K ≤ 1.000001 * (2*c₂) := by
  have a : (1:ℝ) / 0.61 ≤ exp eulerMascheroniConstant := by
    apply le_trans _ (Real.exp_le_exp.mpr Real.one_half_lt_eulerMascheroniConstant.le)
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 5)
    norm_num [sum_range_succ,Nat.factorial]
  have e : exp (-eulerMascheroniConstant) ≤ 0.61 := by
    rw [Real.exp_neg,←one_div,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by norm_num)] at a
    linarith only [a]
  have b := mul_le_mul_of_nonneg_left e positive_c₂.le
  rw [Thin.C,MathlibNt.SieveTheory.SwitchingPrinciple.jurkatRichertUpperLinearSieveFactor,
    if_pos (by norm_num : (2:ℝ) ≤ 3),Barrier.K]
  have u : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [b,positive_c₂,congrArg (fun x : ℝ => c₂*x) u]

theorem density_max (k : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ Q ∈ Pool.pool k X, ∀ b ∈ tails X,
    density X (key (Q,b)) ≤ 4.00004 * (2*c₂) / log X / Barrier.V Q.primeFactors := by
  have cp := Thin.kpos
  have c := Thin.Cpos
  have v := (Barrier.W_limit.comp ztop).eventually
    (gt_mem_nhds (show Barrier.K < 1.000001*Barrier.K by linarith))
  filter_upwards [v,eventually_gt_atTop 1,(growth (by norm_num : (0:ℝ)<0.1)).eventually
    (eventually_ge_atTop 1000002)] with X b x a
  intro Q j
  rintro ⟨q,r⟩ t
  obtain ⟨hq,hr⟩ := mem_sigma.mp t
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  change Barrier.W (z X) * log ((X:ℝ)^(0.249999:ℝ)) < 1.000001*Barrier.K at b
  rw [Real.log_rpow p] at b
  have u : Thin.C * (1.000001 * Barrier.W (z X)) ≤ 4.00004 * (2*c₂) / log X := by
    rw [le_div_iff₀ h]
    linarith only [mul_lt_mul_of_pos_left b c,price_tight,positive_c₂]
  rw [le_div_iff₀ (cost_pos (goodQ j)),density,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (density_cost j hq hr a) c.le).trans u

theorem total_credit (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    credit (blocks k) X ≤ 1.96422 * forecast X * volume k X := by
  obtain ⟨z₀,w⟩ := Switch.estimate
  filter_upwards [row_bound k,density_max k,second,ztop.eventually (eventually_ge_atTop z₀),
    ztop.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with X a b c g y x
  have t := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have cp := positive_c₂
  let f (m : ℕ) := density X m * (slice X m).card
  have e : credit (blocks k) X ≤ ∑ m ∈ blocks k X, f m := by
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
      (w (z X) g y (Switch.panel (panel X) m) (filter_subset _ _)) (Nat.cast_nonneg _)
  unfold blocks at e
  refine e.trans ((sum_image_le_of_nonneg
    (fun m _ => mul_nonneg (nonnegative X m) (Nat.cast_nonneg _))).trans ?_)
  rw [sum_product,volume,Finset.mul_sum]
  apply sum_le_sum
  intro Q j
  have v := cost_pos (goodQ j)
  have p := price_pos j
  have q := Moving.positive x
  calc
    _ ≤ ∑ d ∈ tails X, (4.00004 * 1.00008 * forecast X * price Q) * weight X (Triple.join d) := by
      apply sum_le_sum
      intro d m
      refine (mul_le_mul (b Q j d m) (a Q j d m).2 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      rw [forecast,price]
      ring
    _ ≤ (4.00004 * 1.00008 * forecast X * price Q) * 0.49101 := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left c (by positivity)
    _ ≤ _ := by linarith only [mul_pos q p]

theorem switched {k : ℕ} {A : Packet.Family} (j : Packet.covered A (blocks k)) :
    ∀ᶠ X : ℕ in atTop, ((A X).card:ℝ) ≤ 1.96422 * forecast X * volume k X + 0.000001 * forecast X := by
  filter_upwards [exchange (preparation k) j,total_credit k] with X e c
  exact e.trans (add_le_add c le_rfl)

#print axioms density_max
#print axioms total_credit
#print axioms switched
end
end GapTwo.Chen
