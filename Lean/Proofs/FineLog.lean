module
public import FineKernel
public import RampTail

@[expose] public section


/-! Add the fifth and seventh powers to the rational logarithm. -/
namespace PrimeWindows.Brun
open Finset checks Real
noncomputable section

theorem tight_ratio {u v : ℝ} (a : 0 ≤ u) (b : u < v) :
    log ((v+u)/(v-u)) ≤
     2*((105*u*v^6+35*u^3*v^4+21*u^5*v^2+15*u^7)*(v^2-u^2)+105*u^9)/
       (105*v^7*(v^2-u^2)) := by
  have pos : 0 < v := a.trans_lt b
  have d : 0 < v^2-u^2 := by nlinarith only [mul_pos (sub_pos.mpr b) (show 0 < v+u by positivity)]
  have r : u/v < 1 := (div_lt_one pos).mpr b
  have g := log_div_le_sum_range_add (by positivity : 0 ≤ u/v) r 4
  have id : (1+u/v)/(1-u/v) = (v+u)/(v-u) := by
    have : 0 < 1-u/v := sub_pos.mpr r
    have : 0 < v-u := sub_pos.mpr b
    field_simp
  rw [id] at g
  norm_num [sum_range_succ] at g
  have denom : 0 < 1-(u/v)^2 := by
    nlinarith only [r, show 0 ≤ u/v by positivity]
  calc
    _ ≤ 2*(u/v+(u/v)^3/3+(u/v)^5/5+(u/v)^7/7+(u/v)^9/(1-(u/v)^2)) := by linarith only [g]
    _ = _ := by field_simp; ring

theorem tightDrop {p : ℕ} (hp : 0 < p) (h : p ≤ Y) :
    (0:ℝ) < (tightBot (Y-p) (Y+p):ℝ) ∧
    (437491167594:ℝ)/10^10 - (tightTop (Y-p) (Y+p):ℝ)/tightBot (Y-p) (Y+p) ≤ log p := by
  have sl : Y-p < Y+p := by omega
  have g := tight_ratio (Nat.cast_nonneg (α:=ℝ) (Y-p)) (Nat.cast_lt.mpr sl)
  have pos : 0 < (Y+p)^2-(Y-p)^2 := by
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left sl (by decide))
  have bound : (Y-p)^2 ≤ (Y+p)^2 := Nat.pow_le_pow_left sl.le _
  have id : ((↑(Y+p:ℕ):ℝ)+↑(Y-p:ℕ))/(↑(Y+p:ℕ)-↑(Y-p:ℕ)) = (Y:ℝ)/p := by
    rw [Nat.cast_add,Nat.cast_sub h]
    have : (0:ℝ) < p := by positivity
    have : (0:ℝ) < ↑Y + p - (↑Y-p) := by linarith
    field_simp
    ring
  have ypos : (0:ℝ) < Y := by norm_num [Y]
  rw [id,log_div ypos.ne' (by positivity)] at g
  constructor
  · unfold tightBot
    positivity
  · simp only [tightTop,tightBot,Nat.cast_add,Nat.cast_mul,Nat.cast_sub bound,Nat.cast_ofNat,Nat.cast_pow] at g ⊢
    linarith only [g,floor_log]

theorem fineFraction {p : ℕ} (hp : 0 < p) (h : p ≤ Y) :
    0 < tightDen p ∧ tightNum p ≤ tightDen p ∧
    cubic ((tightNum p:ℝ) / tightDen p) ≤ ramp (log p) := by
  obtain ⟨b,g⟩ := tightDrop hp h
  refine ⟨?_, min_le_left _ _,rise (by positivity) (fraction _ b g) (stages _).2⟩
  have : 0 < tightBot (Y-p) (Y+p) := Nat.cast_pos.mp b
  unfold tightDen
  positivity

theorem tightCoupon_le {a b : ℕ} (_ha : 402 ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (n : ℕ) :
    (tightCoupon a b n : ℝ) ≤ K*((n:ℝ)*(2*(ramp (log (↑(a-1:ℕ):ℝ)) / b))) := by
  unfold tightCoupon
  split
  · have := cutoff_nonneg (log (↑(a-1:ℕ):ℝ))
    rw [Nat.cast_zero]
    positivity
  obtain ⟨d,s,r⟩ := fineFraction (p:=a-1) (by omega) (by omega)
  apply (rounded_credit (b:=b) (by omega) d s n).trans
  gcongr

#print axioms tightCoupon_le
end
end PrimeWindows.Brun
