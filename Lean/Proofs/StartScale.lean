module
public import StartSieve

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


open Real
def depth (b : ℝ) (x : ℕ) := ⌊(x:ℝ)^b⌋₊

theorem depth_high {b : ℝ} (pos : 0 < b) : Tendsto (depth b) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop)

theorem log_level {x : ℕ} {b : ℝ} (p : 0 < b) (h : 0 < x) (a : 2 ≤ depth b x) :
    log x ≤ (2/b) * log (depth b x) := by
  have z : (2:ℝ) ≤ depth b x := by exact_mod_cast a
  have c : (0:ℝ) < x := by positivity
  have q : (0:ℝ) < depth b x := by linarith
  have l : (x:ℝ)^b ≤ (depth b x:ℝ)^2 := by
    have u : (x:ℝ)^b < (depth b x:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have g := Real.log_le_log (by positivity) l
  rw [Real.log_pow,Real.log_rpow c] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm]
  exact_mod_cast g

theorem truncation {b : ℝ} (hb : b ≤ 1/2240) :
    ∀ᶠ x : ℕ in atTop, ((depth b x ^ 280:ℕ):ℝ)^4 * log x ^ 35 ≤ x := by
  have y := (polylog 35 (show (0:ℝ)<1/2 by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [y.eventually (gt_mem_nhds zero_lt_one),late] with x h k
  have xp : (0:ℝ)<x := Nat.cast_pos.mpr k.pos
  have xu : (1:ℝ)≤x := by exact_mod_cast k.pos
  have ln := zero_le_one.trans k.lg
  change log (x:ℝ)^35/(x:ℝ)^(1/2:ℝ) < 1 at h
  rw [div_lt_one (by positivity)] at h
  have v : (depth b x:ℝ)^1120 ≤ (x:ℝ)^(1/2:ℝ) := by
    have z : (depth b x:ℝ) ≤ (x:ℝ)^b := Nat.floor_le (by positivity)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) z 1120).trans ?_
    rw [← Real.rpow_mul_natCast xp.le]
    exact Real.rpow_le_rpow_of_exponent_le xu (by push_cast; linarith)
  rw [Nat.cast_pow,← pow_mul]
  refine (mul_le_mul v h.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add xp,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]

theorem clear_length {b c : ℝ} (hb : b ≤ 1/2) (cp : 0 < c) :
    ∀ᶠ x : ℕ in atTop, depth b x + ⌊c * log (x:ℝ)⌋₊ ≤ x := by
  have t := (polylog 1 (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (gt_mem_nhds (inv_pos.mpr cp)),
    late,(tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num) |>.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2)] with x z h k
  have xp : (0:ℝ)<x := Nat.cast_pos.mpr h.pos
  have xu : (1:ℝ)≤x := by exact_mod_cast h.pos
  have ln := zero_le_one.trans h.lg
  change log (x:ℝ)^1/(x:ℝ)^(1/2:ℝ) < c⁻¹ at z
  change (2:ℝ) ≤ (x:ℝ)^(1/2:ℝ) at k
  rw [pow_one,div_lt_iff₀ (by positivity),← div_eq_inv_mul,lt_div_iff₀ cp,mul_comm] at z
  have a := Nat.floor_le (show 0 ≤ c * log (x:ℝ) by positivity)
  have q : (depth b x:ℝ) ≤ (x:ℝ)^(1/2:ℝ) :=
    (Nat.floor_le (show 0 ≤ (x:ℝ)^b by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le xu hb)
  have m := mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ (x:ℝ)^(1/2:ℝ) by positivity)
  rw [← Real.rpow_add xp,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at m
  exact_mod_cast (show (depth b x:ℝ)+(↑⌊c*log (x:ℝ)⌋₊:ℝ) ≤ x by linarith only [a,q,m,z])
#print axioms clear_length

end
end PrimeWindows.Gap.Frequency
