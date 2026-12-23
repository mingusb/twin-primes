import ReverseLevel

/-! Lower bound for starts n that survive the first sieve and for
which n+2 is prime. The real multiplier is independent of the auxiliary
integer used to make the original Rosser main term reusable. -/
namespace GapTwo.Left
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Filter Classical
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

variable {r a b : ℝ}

theorem moved_limit (hr : 0 < r) (ha : 6/11 < a) (u : a ≤ 5/8) (B : ℝ) :
    Tendsto (fun X : ℕ =>
      Barrier.W (Ordinary.endpoint (auxSize X r)) * log X *
        (jr1965f (ratio (auxSize X r) a) - correction (auxSize X r) a B) *
        (((primes X).card:ℝ) * log X / X)) atTop (𝓝 (2*c₂*(coefficient a/r))) := by
  have l := (product_limit.mul (factor_limit (by linarith : 0 < a) B)).comp (height_limit hr)
  have g := (l.div (height_ratio hr) hr.ne').mul band_limit
  rw [mul_one,coefficient_eq ha u,mul_div_assoc] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 1,(height_limit hr).eventually (eventually_gt_atTop 1)]
    with X x y
  have xl := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have yl := Real.log_pos (by exact_mod_cast y : 1 < (height X r:ℝ))
  dsimp only [Pi.div_apply,Function.comp_apply,auxSize]
  field_simp

theorem mass_lower (hr : 0 < r) (ha : 6/11 < a) (u : a ≤ 5/8)
    (h : b < coefficient a/r) :
    ∀ᶠ X : ℕ in atTop, b*forecast X <
      density (auxSize X r) (power (auxSize X r) a) * (primes X).card := by
  obtain ⟨B,t⟩ := rosser ha u
  have g := mul_lt_mul_of_pos_left h (mul_pos (by norm_num : (0:ℝ)<2) positive_c₂)
  filter_upwards [(height_limit hr).eventually t,(moved_limit hr ha u B).eventually
    (lt_mem_nhds g),eventually_gt_atTop 1] with X k m x
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have v := mul_lt_mul_of_pos_right m (by positivity : 0 < (X:ℝ)/(log X)^2)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _))
  unfold forecast auxSize at *
  convert v using 1 <;> field_simp

theorem two_negligible {e : ℝ} (h : 0 < e) :
    ∀ᶠ X : ℕ in atTop, 2 < e * forecast X := by
  have v : Tendsto (fun X : ℕ => (log X / (X:ℝ)^(1/2:ℝ))^2) atTop (𝓝 (0^2:ℝ)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at v
  filter_upwards [v.eventually (gt_mem_nhds (mul_pos h positive_c₂)),eventually_gt_atTop 1]
    with X a x
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  rw [div_pow,←Real.rpow_mul_natCast xp.le,show 1/2*((2:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one,div_lt_iff₀ xp] at a
  rw [forecast,←mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [a]

theorem prime_lower (hr : 0 < r) (ha : 6/11 < a) (u : a ≤ 5/8) (h : r*a < 1/2)
    (hb : b < coefficient a/r) :
    ∀ᶠ X : ℕ in atTop, b * forecast X < ((plus X (auxSize X r)).card:ℝ) := by
  let ε := (coefficient a/r-b)/3
  have e : 0 < ε := by unfold ε; linarith
  have k : b + 2*ε < coefficient a/r := by unfold ε;linarith
  filter_upwards [mass_lower hr ha u k,lower_count hr ha h e,two_negligible e] with X m f n
  have d : ((pre X (auxSize X r)).card:ℝ) ≤ (plus X (auxSize X r)).card + 2 := by
    exact_mod_cast trim X (auxSize X r)
  linarith only [m,d,f,n]

#print axioms moved_limit
#print axioms two_negligible
#print axioms prime_lower
end
end GapTwo.Left
