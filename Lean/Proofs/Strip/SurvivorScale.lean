module
public import Strip.SurvivorModel

@[expose] public section


/-! The floor in the level and the shift at the endpoint both
disappear in the logarithmic scale. The exact limiting ratio determines
the Jurkat–Richert main term. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open scoped Topology
noncomputable section

variable {α : ℝ}

theorem height_limit (p : 0 < α) : Tendsto (fun X => height X α) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_nat_floor_atTop.comp (tendsto_power p))

theorem height_log (p : 0 < α) : Tendsto (fun X => log (height X α)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (height_limit p))

theorem logX : Tendsto (fun X : ℕ => log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem endpoint_limit : Tendsto endpoint atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_power (by norm_num : (0:ℝ) < 3/11))
  intro X
  exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) X]) (by norm_num)

theorem adjust {f g : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (r : Tendsto (fun X => f X / g X) atTop (𝓝 c)) (n : c ≠ 0)
    (h : Tendsto (fun X => log (g X) / log X) atTop (𝓝 α)) :
    Tendsto (fun X => log (f X) / log X) atTop (𝓝 α) := by
  have e := ((r.log n).div_atTop logX).add h
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    hg.eventually (eventually_gt_atTop 0)] with X a b
  rw [Real.log_div a.ne' b.ne',sub_div,sub_add_cancel]

theorem height_ratio (p : 0 < α) :
    Tendsto (fun X => log (height X α) / log X) atTop (𝓝 α) := by
  refine adjust (tendsto_natCast_atTop_atTop.comp (height_limit p)) (tendsto_power p)
    ?_ one_ne_zero ?_
  · have a := (tendsto_nat_floor_div_atTop.comp (tendsto_power p)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_power p))
    rw [add_zero] at a
    apply a.congr'
    filter_upwards with X
    simp [height,add_div]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 1] with X h
    have l := Real.log_pos (by exact_mod_cast h : 1 < (X:ℝ))
    rw [Real.log_rpow (by positivity),mul_div_cancel_right₀ _ l.ne']

theorem endpoint_ratio :
    Tendsto (fun X => log (endpoint X) / log X) atTop (𝓝 (3/11:ℝ)) := by
  have b : Tendsto (fun X : ℕ => 2*(X:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun X => by linarith [Nat.cast_nonneg (α:=ℝ) X])
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t : Tendsto (fun X : ℕ => log (2*(X:ℝ)+2) / log X) atTop (𝓝 1) := by
    refine adjust b tendsto_natCast_atTop_atTop ?_ (by norm_num : (2:ℝ) ≠ 0) ?_
    · have k := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 2
      rw [add_zero] at k
      apply k.congr'
      filter_upwards [eventually_gt_atTop 0] with X x
      field_simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 1] with X x
      exact (div_self (Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))).ne').symm
  have u := t.const_mul (3/11)
  rw [mul_one] at u
  apply u.congr'
  filter_upwards with X
  simp only [endpoint,Real.log_rpow (by positivity : 0 < 2*(X:ℝ)+2),mul_div_assoc]

theorem endpoint_plus :
    Tendsto (fun X => log (endpoint X+1) / log X) atTop (𝓝 (3/11:ℝ)) := by
  apply adjust _ endpoint_limit _ one_ne_zero endpoint_ratio
  · exact tendsto_atTop_mono (fun X => le_add_of_nonneg_right zero_le_one) endpoint_limit
  · have a := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop endpoint_limit).const_add 1
    rw [add_zero] at a
    apply a.congr'
    filter_upwards [endpoint_limit.eventually (eventually_gt_atTop 0)] with X h
    rw [add_div,div_self h.ne']

theorem ratio_limit (p : 0 < α) :
    Tendsto (fun X => ratio X α) atTop (𝓝 (α / (3/11))) := by
  apply ((height_ratio p).div endpoint_plus (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  exact div_div_div_cancel_right₀ (Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))).ne' _ _

theorem product_limit :
    Tendsto (fun X => Barrier.W (endpoint X) * log X) atTop (𝓝 (Barrier.K / (3/11))) := by
  apply ((Barrier.W_limit.comp endpoint_limit).div endpoint_ratio (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop 1,endpoint_limit.eventually (eventually_gt_atTop 1)]
    with X x y
  have a := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have b := Real.log_pos y
  dsimp only [Pi.div_apply,Function.comp_apply]
  field_simp

#print axioms ratio_limit
#print axioms product_limit
end
end Strip.Survivor.Ordinary
