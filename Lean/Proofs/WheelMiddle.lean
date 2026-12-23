module
public import WheelGridWidth

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

namespace Grid

theorem coverage {x : ℝ} (lo : 0.029 ≤ x) (hi : x ≤ 25) :
    ∃ i : ℕ, i < 2000 ∧ point i ≤ 4-log x ∧ 4-log x ≤ point (i+1) := by
  have b : (40:ℝ) ≤ exp 4 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have p : 0 < x := by linarith
  have a := (log_le_iff_le_exp p).mpr (show x ≤ exp 4 by linarith)
  have z : -4 < log x := by
    rw [Real.lt_log_iff_exp_lt p,exp_neg,←one_div,div_lt_iff₀ (exp_pos _)]
    nlinarith
  let i := ⌊250*(4-log x)⌋₊
  have l : (i:ℝ) ≤ 250*(4-log x) := Nat.floor_le (by linarith)
  have u : 250*(4-log x) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,?_,?_,?_⟩
  · exact_mod_cast (show (i:ℝ) < 2000 by linarith)
  · unfold point; linarith
  unfold point
  push_cast
  linarith

theorem middle {x : ℝ} (lo : 0.029 ≤ x) (hi : x ≤ 25) :
    |res ∅ x| ≤ 0.145*x ∧ |res ∅ x| ≤ 0.116*√x ∧
    (4 ≤ x → |res ∅ x| ≤ 0.031*x) ∧ (x ≤ 1 → |res ∅ x| ≤ 0.1*√x) := by
  obtain ⟨i,d,u,v⟩ := coverage lo hi
  have h := every i d
  simp only [test,decide_eq_true_eq] at h
  have t := enclosure lo u v
  obtain ⟨a,b⟩ := coords (by linarith : 0 < x) u v
  have q := sqrt_le_sqrt a
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨t.trans ?_,t.trans ?_,fun e => t.trans ?_,fun e => t.trans ?_⟩
  · have l := constant_test 145 h1
    rw [Nat.cast_ofNat] at l
    linarith
  · have l := root_test 116 h2
    rw [Nat.cast_ofNat] at l
    linarith
  · have hR : 4*B ≤ right i := by
      have r := e.trans b
      rw [val,le_div_iff₀ b0] at r
      exact_mod_cast r
    have l := constant_test 31 (h3 hR)
    rw [Nat.cast_ofNat] at l
    linarith
  have hL : left i ≤ B := by
    have l := a.trans e
    rw [val,div_le_iff₀ b0,one_mul] at l
    exact_mod_cast l
  have l := root_test 100 (h4 hL)
  rw [Nat.cast_ofNat] at l
  linarith



end Grid

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
