module
public import Strip.Ranges

@[expose] public section


/-! Bounding the number of ordered prime products before the last
primality test. Both moving endpoints are retained. -/
namespace Strip
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

variable {X m : ℕ} {u v y η b : ℝ}

theorem prefix_diff (f : ℕ → ℝ) {lo hi : ℕ} (le : lo ≤ hi) :
    ∑ n ∈ Ioc lo hi, f n =
    (∑ n ∈ range (hi+1), f n) - ∑ n ∈ range (lo+1), f n := by
  have e : Ioc lo hi = Ico (lo+1) (hi+1) := by
    ext x
    rw [mem_Ioc,mem_Ico]
    omega
  rw [e,eq_sub_iff_add_eq,add_comm]
  exact sum_range_add_sum_Ico f (Nat.succ_le_succ le)

theorem slice_card (le : bot X m ≤ top X m) :
    ((slice X m).card:ℝ) = realPrimeCount (top X m) - realPrimeCount (bot X m) := by
  have e := prefix_diff (fun n => if n.Prime then (1:ℝ) else 0) (Nat.floor_mono le)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  exact e

theorem relative_error (hp : 0 < η) :
    ∀ᶠ y : ℝ in atTop, |principalError y| ≤ η*y/log y := by
  obtain ⟨C,_,x,h⟩ := principal_moving_term_bound 2 (by norm_num)
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/η))] with y hx hy hg
  have ly := Real.log_pos (by linarith : 1 < y)
  have hy1 : ((1:ℕ):ℝ) ≤ √y := by
    rw [Nat.cast_one,Real.one_le_sqrt]
    linarith
  have hi := h y hx 1 (by decide) hy1 y hy (by simp)
  rw [Nat.cast_one,div_one,Real.rpow_two] at hi
  refine hi.trans ?_
  have c := (div_le_iff₀' hp).mp hg
  field_simp
  nlinarith

theorem integral_upper (hy : 2 ≤ y) (hu : y ≤ u) (hv : u ≤ v) :
    wuLi v - wuLi u ≤ (v-u)/log y := by
  have h := liuLogarithmicIntegrand_intervalIntegrable_of_two_le (hy.trans hu) hv
  have t := liuLogarithmicIntegrand_intervalIntegrable (hy.trans hu)
  unfold wuLi liuLogarithmicIntegral
  rw [←intervalIntegral.integral_add_adjacent_intervals t h,add_sub_add_left_eq_sub,
    add_sub_cancel_left]
  calc
    _ ≤ ∫ _x in u..v, 1/log y := by
      apply intervalIntegral.integral_mono_on hv h intervalIntegrable_const
      intro z hz
      exact div_le_div₀ zero_le_one le_rfl (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (hu.trans hz.1))
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul];ring

theorem difference (hp : 0 < η) (hy : 2 ≤ y) (hu : y ≤ u)
    (hv : u ≤ v) (d : v-u = y) (size : u+v ≤ 5*y)
    (e : |principalError u| ≤ η*u/log u) (f : |principalError v| ≤ η*v/log v) :
    realPrimeCount v - realPrimeCount u ≤ (1+5*η)*(y/log y) := by
  have ly := Real.log_pos (by linarith : 1 < y)
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have a := e.trans (div_le_div₀ (by positivity) le_rfl ly
    (Real.log_le_log (by linarith) hu))
  have b := f.trans (div_le_div₀ (by positivity) le_rfl ly
    (Real.log_le_log (by linarith) (hu.trans hv)))
  have g := integral_upper hy hu hv
  rw [d] at g
  have c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left size hp.le) ly.le
  have l := (abs_le.mp a).1
  have r := (abs_le.mp b).2
  unfold Wu2004MeanValue.principalError at l r
  rw [mul_add,add_div] at c
  rw [show (1+5*η)*(y/log y) = y/log y + η*(5*y)/log y by ring]
  linarith only [g,c,l,r]

def products (X : ℕ) (b : ℝ) := ∑ m ∈ factors X b, ((slice X m).card:ℝ)

theorem products_nn (X : ℕ) (b : ℝ) : 0 ≤ products X b :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem products_upper (hp : 0 < η) (hb : b < 3/5) :
    ∀ᶠ X : ℕ in atTop, products X b ≤ (1+5*η)*((X:ℝ)/log X)*total X b := by
  obtain ⟨C,h⟩ := eventually_atTop.mp (relative_error hp)
  filter_upwards [min_size hb C,min_size hb 2,eventually_ge_atTop 2] with X n e hx
  unfold products total
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have p := (factor_iff.mp hm).2.2.pos
  have pm : (0:ℝ) < m := by exact_mod_cast p
  have px : (2:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨_,lu,_⟩ := endpoints hx p (e m hm)
  have lb : (X:ℝ)/m ≤ bot X m :=
    div_le_div_of_nonneg_right (by linarith) pm.le
  have ge := (n m hm).trans lb
  have d : top X m - bot X m = (X:ℝ)/m := by unfold top bot;ring
  have s : bot X m + top X m ≤ 5*((X:ℝ)/m) := by
    unfold top bot
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) pm.le
  have w := difference hp (e m hm) lb lu d s (h _ ge) (h _ (ge.trans lu))
  rw [slice_card lu,mul_assoc,←weight_identity (by omega) p]
  exact w

theorem product_bound (hp : 0 < η) (lo : 1/2 < b) (hi : b < 3/5) :
    ∀ᶠ X : ℕ in atTop, products X b ≤ (1+5*η)*(price b+η)*((X:ℝ)/log X) := by
  have r := total_limit (a_lt.trans lo) (by linarith : b < 1)
  filter_upwards [products_upper hp hi,r.eventually
    (gt_mem_nhds (by linarith : price b < price b+η)),eventually_gt_atTop 1] with X h g hx
  have p := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  rw [mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (le_of_lt g) (by positivity))

#print axioms product_bound

end
end Strip
