module
public import Strip.Scale
public import Strip.Mass
public import MathlibNt.Wu2004MeanValue.PrimeCenteredDistribution

@[expose] public section


/-! Check every power range in the distribution theorem. The common
parameter is 4X, large enough for both endpoints of the product. -/
namespace Strip
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

def scale (X : ℕ) := 4*X
theorem scale_cast (X : ℕ) : (scale X:ℝ) = 4 * (X:ℝ) := by simp [scale]
theorem scale_limit : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun X => show X ≤ scale X by unfold scale; omega) tendsto_id

variable {X m d : ℕ} {b δ : ℝ}

theorem halfslot : ∀ᶠ X : ℕ in atTop, (scale X:ℝ)^(1/4:ℝ) ≤ (X:ℝ)^a := by
  have e := power_gap (C:=(4:ℝ)^(1/4:ℝ)) (show (1:ℝ)/4 < a by norm_num [a])
  filter_upwards [e] with X h
  rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity)]
  exact h

theorem height_le (h : 0 < X) (q : δ < 1/2) :
    (radius X δ:ℝ) ≤ (scale X:ℝ)^(1/4-δ/2 : ℝ) := by
  have m : aux X ≤ scale X := (twice h).trans (by unfold scale; omega)
  refine (Nat.floor_le (by positivity : 0 ≤ (aux X:ℝ)^(1/4-δ/2:ℝ))).trans ?_
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast m) (by linarith)

theorem size_le (h : 0 < X) (p : 0 < δ) (q : δ < 1/2) :
    (radius X δ:ℝ) ≤ (scale X:ℝ)^(1/4 : ℝ) := by
  have sc : (1:ℝ) ≤ scale X := by exact_mod_cast (show 1 ≤ scale X by unfold scale; omega)
  exact (height_le h q).trans (Real.rpow_le_rpow_of_exponent_le sc (by linarith))

theorem level_small (B : ℝ) (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop,
      (limitQ X δ:ℝ) ≤ √(scale X:ℝ) / Real.log (scale X:ℝ) ^ B := by
  filter_upwards [scale_limit.eventually (eventually_log_rpow_le_rpow B δ p),
    eventually_gt_atTop 0] with X h x
  have u : 1 < (scale X:ℝ) := by exact_mod_cast (show 1 < scale X by unfold scale; omega)
  have v : (0:ℝ) < scale X := by linarith
  have l := Real.log_pos u
  rw [limitQ,Nat.cast_pow,Real.sqrt_eq_rpow,le_div_iff₀ (by positivity)]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (height_le x q) 2)
    h (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_mul_natCast v.le,←Real.rpow_add v]
  congr 1
  push_cast
  ring

theorem filtered_factor (h : 1 < X)
    (slot : (scale X:ℝ)^(1/4:ℝ) ≤ (X:ℝ)^a)
    (hb : b < 3/5) (k : m ∈ factors X b) :
    (scale X:ℝ)^(1/4:ℝ) ≤ m ∧ (m:ℝ) ≤ (scale X:ℝ)^(1-1/4:ℝ) := by
  obtain ⟨l,u,_⟩ := factor_iff.mp k
  have px : (1:ℝ) ≤ X := by exact_mod_cast h.le
  have le : (X:ℝ) ≤ scale X := by rw [scale_cast]; linarith
  exact ⟨slot.trans l.le,u.trans ((Real.rpow_le_rpow_of_exponent_le px
    (show b ≤ 1-1/4 by linarith)).trans
    (Real.rpow_le_rpow (by positivity) le (by norm_num)))⟩

theorem min_size (hb : b < 3/5) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ m ∈ factors X b, C ≤ (X:ℝ)/m := by
  filter_upwards [(tendsto_power (by linarith : 0 < 1-b)).eventually
    (eventually_ge_atTop C),eventually_gt_atTop 0] with X h x
  intro m hm
  obtain ⟨_,hi,k⟩ := factor_iff.mp hm
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr k.pos
  rw [Real.rpow_sub (by positivity),Real.rpow_one] at h
  exact h.trans (div_le_div₀ (by positivity) le_rfl pm hi)

theorem endpoints (hx : 2 ≤ X) (hm : 0 < m) (lo : 2 ≤ (X:ℝ)/m) :
    2 ≤ bot X m ∧ bot X m ≤ top X m ∧ (m:ℝ)*top X m ≤ scale X := by
  have px : (2:ℝ) ≤ X := by exact_mod_cast hx
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  unfold bot top
  rw [scale_cast,mul_div_cancel₀ _ pm.ne']
  exact ⟨lo.trans (div_le_div_of_nonneg_right (by linarith) pm.le),
    div_le_div_of_nonneg_right (by linarith) pm.le,by linarith⟩

theorem no_small_factor (k : m.Prime) (l : radius X δ < m) (h : d ∣ moduli X δ) :
    m.Coprime d := by
  apply k.coprime_iff_not_dvd.mpr
  intro bad
  have lim := (prime_dvd_liuPaperQModulus k).mp (bad.trans h)
  exact l.not_ge lim.1

theorem two_coprime (h : d ∣ moduli X δ) : Nat.Coprime 2 d := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro bad
  have lim := (prime_dvd_liuPaperQModulus Nat.prime_two).mp (bad.trans h)
  exact lim.2 ((even_iff_two_dvd.mp (even_aux X)))

#print axioms level_small
#print axioms no_small_factor
end
end Strip
