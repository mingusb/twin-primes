module
public import SwitchFinite

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


theorem reserve_scale (b : ℕ) :
    ∀ᶠ x : ℕ in atTop, 16*(log x)^(b*2) ≤ x := by
  have z := (isLittleO_log_rpow_rpow_atTop (↑(b*2)) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : 0 < (1:ℝ)/16)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually z, eventually_gt_atTop (1:ℕ)] with x h v
  have u : 0<log x := log_pos (by exact_mod_cast v)
  have w : (log x)^(b*2) ≤ 1/16*(x:ℝ) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg u.le _),
      Real.norm_of_nonneg (Nat.cast_nonneg x)] using h
  linarith only [w]

theorem low_scale {k : Kernel} {ε : ℝ} {b : ℕ} (p : 0 < ε)
    (test : Testable k ε) (big : 1<x)
    (f : 16*(log x)^(b*2) ≤ x) (small : k.y^4 ≤ x) :
    |delta k| ≤ ((x:ℝ)+k.y) / (log x)^b := by
  have lx : 0 < log x := log_pos (by exact_mod_cast big)
  have se : (k.y:ℝ)^4 ≤ x := by exact_mod_cast small
  apply (small_boxes p.le test).trans
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg k.y))
  have r := mul_le_mul se f (by positivity) (Nat.cast_nonneg _)
  rw [pow_mul] at r
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  calc
    _ = (k.y:ℝ)^4 * (16*((log x)^b)^2) := by ring
    _ ≤ _ := by simpa only [sq] using r

theorem high_scale {k : Kernel} {b : ℕ} (hx : 1<x) (hy : 1<k.y)
    (cost : |delta k| ≤ envelope k.y (b+1))
    (big : 4*4^b ≤ log x) (wide : x ≤ k.y^4) :
    |delta k| ≤ ((x:ℝ)+k.y)/(log x)^b := by
  have lx : 0 < log x := log_pos (by exact_mod_cast hx)
  have ly : 0 < log k.y := log_pos (by exact_mod_cast hy)
  have lo : log x ≤ 4*log k.y := by
    have w : (x:ℝ) ≤ (k.y:ℝ)^4 := by exact_mod_cast wide
    simpa only [log_pow,Nat.cast_ofNat] using
      log_le_log (show 0<(x:ℝ) by exact_mod_cast (show 0<x by omega)) w
  have est : (log x)^b ≤ (log k.y)^(b+1) := by
    apply (pow_le_pow_left₀ lx.le lo b).trans
    rw [mul_pow,pow_succ,mul_comm ((log k.y)^b)]
    exact mul_le_mul_of_nonneg_right (by linarith only [lo,big]) (by positivity)
  apply cost.trans
  exact div_le_div₀ (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg x)) (by positivity) est

/-- A single threshold in the outer variable, with no minimum scale on y. -/
theorem all_scales (d : AP) {ε : ℝ} (e : 0 < ε) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ k : Kernel, Testable k ε →
      |delta k| ≤ ((x:ℝ)+k.y)/(log x)^B := by
  obtain ⟨N,cost⟩ := d ε e (B+1)
  have ll : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [reserve_scale B, eventually_gt_atTop (1:ℕ),
    ll.eventually (eventually_ge_atTop (4*4^B)),eventually_ge_atTop (N^4)]
    with x c h l r
  intro k t
  rcases le_total (k.y^4) x with a|a
  · exact low_scale e t h c a
  have n : N ≤ k.y := by
    by_contra! hn
    exact (not_lt_of_ge (r.trans a)) (Nat.pow_lt_pow_left hn (show 4 ≠ 0 by decide))
  have hy : 1<k.y := by obtain ⟨_,_,_,_,p,_⟩ := t; exact p.1
  exact high_scale h hy (cost k n t) l a

#print axioms all_scales
#print axioms reserve_scale
#print axioms low_scale
#print axioms high_scale

end
end Calculator.Switching
