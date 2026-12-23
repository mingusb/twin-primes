import WheelPotential

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

theorem distant {y : ℝ} (hy : 5 ≤ y) : |res ∅ (y^2)| ≤ 0.066*y := by
  have p : 0 < y := by linarith
  have e : log 7.3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  have m := Real.log_le_sub_one_of_pos (show 0 < y/7.3 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at m
  rw [show y/7.3=y*10/73 by ring] at m
  linarith only [m,far hy,p,e]

theorem off_axis (n : ℕ) {t : ℝ} (hn : 11 ≤ n) (ht : 0.5 ≤ t) :
    ticket ∅ (t^2) n ≤ 0.066*t/n := by
  have h : 11 ≤ (n:ℝ) := by exact_mod_cast hn
  have d := distant (show 5 ≤ (n:ℝ)*t by nlinarith)
  rw [ticket,←mul_pow]
  have z : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity),sq (n:ℝ),←mul_assoc,div_mul_cancel₀ _ z.ne']
  linarith

theorem initial_small {t : ℝ} (ht : 0 < t) (h : t ≤ 0.5) :
    ledger t 4 ≤ 0.155*t := by
  have e : |res ∅ (t^2)| ≤ 0.145*t^2 := by
    rcases le_total (t^2) 0.029 with r|r
    · exact tiny (by positivity) r
    exact (Grid.middle r (by nlinarith)).1
  rw [starts,cheap (by linarith),tail]
  linarith only [e,mul_le_mul_of_nonneg_left A_bounds.2.1.2 ht.le,
    mul_le_mul_of_nonneg_left h ht.le,ht]

theorem initial_large {t : ℝ} (h : 0.5 ≤ t) : ledger t 14 ≤ 0.155*t := by
  have e := off_axis 11 le_rfl h
  have f := off_axis 13 (by decide) h
  norm_num only [Nat.cast_ofNat] at e f
  rw [begin14]
  have ht : 0 < t := by linarith
  by_cases q : t ≤ 1
  · have b := (Grid.middle (x:=t^2) (by nlinarith) (by nlinarith)).2.2.2 (by nlinarith)
    rw [Real.sqrt_sq ht.le] at b
    have c := cap_falls (x:=5) (y:=11*t) (by norm_num) (by linarith) (by positivity)
    rw [high_price le_rfl,tail] at c
    have d : price (11*t) ≤ 0.48*1.61/5 := by linarith only [c,A_bounds.2.1.2]
    linarith only [ht,b,e,f,mul_le_mul_of_nonneg_left d ht.le]
  have b : |res ∅ (t^2)| ≤ 0.116*t := by
    rcases le_total t 5 with v|v
    · have z := (Grid.middle (x:=t^2) (by nlinarith) (by nlinarith)).2.1
      rwa [Real.sqrt_sq ht.le] at z
    linarith only [distant v,ht]
  have c := cap_falls (x:=11) (y:=11*t) (by norm_num) (by linarith) (by positivity)
  rw [high_price (by norm_num : (5:ℝ) ≤ 11),tail] at c
  have d : price (11*t) ≤ 0.48*2.4/11 := by linarith only [c,A_bounds.2.2]
  linarith only [ht,b,e,f,mul_le_mul_of_nonneg_left d ht.le]

theorem uniform_start : goal := by
  intro x hx s hs
  let n := s.sup id + 14
  have sub : s ⊆ rough n := by
    intro i hi
    have h : i ≤ s.sup id := Finset.le_sup (f:=id) hi
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold n;omega),(hs _ hi).1⟩
  have t := Real.sqrt_pos.mpr hx
  have j : 14 ≤ n := by unfold n; omega
  have low : ∑ i ∈ s, ticket ∅ x i ≤ spent (√x) n := by
    rw [spent,Real.sq_sqrt hx.le]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; unfold ticket;positivity)
  rcases le_total (√x) 0.5 with w|w
  · exact low.trans ((later le_rfl (by omega : 4 ≤ n) t).trans (initial_small t w))
  exact low.trans ((later (by decide) j t).trans (initial_large w))

theorem weight_lower : Lower normal := lower uniform_start
theorem weight_upper : Upper normal := upper uniform_start

#print axioms uniform_start
#print axioms weight_lower
#print axioms weight_upper

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
