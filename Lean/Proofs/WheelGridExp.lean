module
public import WheelFixed

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

namespace Grid

theorem unit_one : val B = 1 := div_self b0.ne'
theorem stage1 (j : ℕ) :
    val (j/2^28) ≤ val j/2^28 ∧ val j/2^28 ≤ val (j/2^28 + 1) := by
  have a := fst_bound j (2^28) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at a
  unfold val
  rw [div_right_comm (j:ℝ)]
  exact ⟨div_le_div_of_nonneg_right a.1 b0.le,div_le_div_of_nonneg_right a.2 b0.le⟩

theorem exp_bounds (j : ℕ) :
    val (loExp j) ≤ exp (-(val j)) ∧ exp (-(val j)) ≤ val (hiExp j) := by
  let x := val j/2^28
  have h := stage1 j
  have hb : val (B - (j/2^28 + 1)) ≤ exp (-x) := by
    by_cases u : j/2^28 + 1 ≤ B
    · have h0 : val (B - (j/2^28+1)) = val B - val (j/2^28+1) := by
        rw [val,Nat.cast_sub u,sub_div];rfl
      rw [h0,unit_one]
      have h2 : x ≤ val (j/2^28 + 1) := h.2
      linarith only [h2,Real.add_one_le_exp (-x)]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge u),val,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  have hi : exp (-x) ≤ val (B*B/(B+j/2^28)+1) := by
    refine le_trans ?_ (div_scale B (B+j/2^28)
      (Nat.add_pos_left (by decide : 0 < B) _)).2
    rw [vadd,unit_one,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg zero_lt_one (vp _))
      (by have h1 : val (j/2^28) ≤ x := h.1; linarith only [h1,Real.add_one_le_exp x])
  have eq : (2:ℝ)^28*(-x) = -val j := by unfold x;ring
  have l := down_ok hb 28
  have u := up_ok hi 28
  rw [eq] at l u
  exact ⟨l,u⟩

theorem base_exp : 0 < loExp (4*B) ∧ 0 < hiExp (4*B) := by decide +kernel

def point (i : ℕ) : ℝ := (i:ℝ)/250

theorem val_unit (i : ℕ) : val (i*unit) = point i := by
  unfold val point unit B
  rw [Nat.cast_mul]
  norm_num
  ring

theorem val_base : val (4*B) = 4 := by
  rw [val,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ b0.ne']

theorem coords {x : ℝ} (hx : 0 < x) {i : ℕ}
    (u : point i ≤ 4-log x) (v : 4-log x ≤ point (i+1)) :
    val (left i) ≤ x ∧ x ≤ val (right i) := by
  have a := (exp_bounds ((i+1)*unit)).1
  have b := (exp_bounds (i*unit)).2
  have c := exp_bounds (4*B)
  rw [val_unit] at a b
  rw [val_base] at c
  have hx' : x = exp (log x-4)/exp (-4) := by
    rw [←exp_sub,sub_neg_eq_add,sub_add_cancel,exp_log hx]
  constructor
  · refine (div_scale _ _ base_exp.2).1.trans ?_
    rw [hx']
    exact div_le_div₀ (exp_pos _).le (a.trans (exp_le_exp.mpr (by linarith)))
      (exp_pos _) c.2
  refine le_trans ?_ (div_scale _ _ base_exp.1).2
  rw [hx']
  exact div_le_div₀ (vp _) ((exp_le_exp.mpr (by linarith)).trans b)
    (div_pos (by exact_mod_cast base_exp.1) b0) c.1

end Grid

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
