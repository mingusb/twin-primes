module
public import MirrorPowers

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem slowly (j : ℕ) (h : 0 < j) :
    Tendsto (fun X : ℕ => (log X)^j / √(X:ℝ)) atTop (𝓝 0) := by
  let r : ℝ := (1/2)/j
  have u : 0 < r := by unfold r; positivity
  have w : Tendsto (fun X : ℕ => (log X / (X:ℝ)^r)^j) atTop (𝓝 (0^j:ℝ)) :=
    ((isLittleO_log_rpow_atTop u).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).pow j
  rw [zero_pow h.ne'] at w
  refine w.congr' (Eventually.of_forall fun X => ?_)
  change (log X / (X:ℝ)^r)^j = (log X)^j / √(X:ℝ)
  rw [div_pow,←rpow_mul_natCast (Nat.cast_nonneg _),
    show r*(j:ℝ) = 1/2 from div_mul_cancel₀ _ (by positivity),sqrt_eq_rpow]

theorem small_powers (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (log X)^j * extras X ≤ ε * forecast X := by
  obtain ⟨C,l⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have c := positive_c₂
  have u : Tendsto (fun X : ℕ => |C| * ((log X)^(j+2)/√(X:ℝ))) atTop (𝓝 0) := by
    simpa using (slowly (j+2) (by omega)).const_mul |C|
  filter_upwards [eventually_gt_atTop 1,u.eventually (gt_mem_nhds
    (show 0 < ε*c₂ by positivity))] with X x b
  have p : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h := log_pos (by exact_mod_cast x : (1:ℝ) < X)
  have t : √(2*(X:ℝ)+2) ≤ 2*√(X:ℝ) := by
    have w : 1 < (X:ℝ) := by exact_mod_cast x
    calc
      _ ≤ √(4*(X:ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)];norm_num
  have k := (powers X).trans ((l _).trans
    (mul_le_mul (le_abs_self C) t (sqrt_nonneg _) (abs_nonneg _)))
  refine (mul_le_mul_of_nonneg_left k (pow_nonneg h.le j)).trans ?_
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),pow_add] at b
  have a := mul_le_mul_of_nonneg_right b.le (Real.sqrt_nonneg X)
  rw [mul_assoc (ε*c₂),Real.mul_self_sqrt p.le] at a
  rw [forecast,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [a]


end
end GapTwo.Mirror
