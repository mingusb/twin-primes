module
public import FanTotals

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


theorem ratio (a b c d e L : ℝ) (h : 0 < L) :
    value (bary ![a/(6*L),b/(6*L),c/(6*L),d/(6*L),e/(6*L)]) =
    1 / (((6*L-a-b-c-d-e)*a*b*c*d*e)/(6*L)^6) := by
  apply congrArg (fun x : ℝ => 1/x)
  simp [bary,put,Fin.prod_univ_succ,Fin.sum_univ_succ]
  field_simp
  ring

theorem less {a b c d e v L : ℕ} (hl : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (h : a+b+c+d+e < 6*L) :
    ((scale*16*v*6^6*L / (5*120*a*b*c*d*e*(6*L-a-b-c-d-e)) : ℕ):ℝ)/(scale:ℝ)
    ≤ 16/5 * ((v:ℝ)/(L:ℝ)^5 * (value (bary ![(a:ℝ)/(6*L),(b:ℝ)/(6*L),
      (c:ℝ)/(6*L),(d:ℝ)/(6*L),(e:ℝ)/(6*L)]) / ((Nat.factorial 5):ℝ))) := by
  have hh : 0 < 6*L-a-b-c-d-e := by omega
  have x : (0:ℝ) < 6*L-a-b-c-d-e := by
    have y := show (a:ℝ)+b+c+d+e < 6*L by exact_mod_cast h
    linarith
  have y : (0:ℝ) < scale := by norm_num [scale]
  have u {n t : ℕ} (p : 0 < t) : ((n/t : ℕ) : ℝ) ≤ (n:ℝ)/t := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < t)]
    exact_mod_cast Nat.div_mul_le_self n t
  refine le_trans (div_le_div_of_nonneg_right (u (by positivity)) y.le) (le_of_eq ?_)
  rw [ratio _ _ _ _ _ _ (by positivity)]
  rw [show Nat.factorial 5 = 120 by decide]
  push_cast [Nat.cast_sub (show e ≤ 6*L-a-b-c-d by omega),
    Nat.cast_sub (show d ≤ 6*L-a-b-c by omega),Nat.cast_sub (show c ≤ 6*L-a-b by omega),
    Nat.cast_sub (show b ≤ 6*L-a by omega),Nat.cast_sub (show a ≤ 6*L by omega)]
  field_simp
  ring
