import ParityRows

/-! Transfer the prime-factor volume estimates to the two limiting scores.
The analytic estimates are hypotheses. The factor identities are exact. -/
namespace ShiftTest.ParityRows
open Filter Topology Real
noncomputable section

def unit (X : ℕ) : ℝ := X / log X

structure Volumes (g : ℕ → ℝ) (v₃ v₄ : ℝ) : Prop where
  prime : Tendsto (fun X => bucket g 1 X / unit X) atTop (𝓝 1)
  pair : Tendsto (fun X => bucket g 2 X / unit X) atTop (𝓝 (log 4))
  triple : Tendsto (fun X => bucket g 3 X / unit X) atTop (𝓝 v₃)
  four : Tendsto (fun X => bucket g 4 X / unit X) atTop (𝓝 v₄)
  close : Tendsto (fun X => narrowTwo g X / unit X) atTop (𝓝 (log (101/99)))
  triple_nonneg : 0 ≤ v₃
  triple_le : v₃ ≤ 5/3
  four_nonneg : 0 ≤ v₄

lemma normalized (A B : ℕ → ℝ) {a b : ℝ}
    (hA : Tendsto (fun X => A X / unit X) atTop (𝓝 a))
    (hB : Tendsto (fun X => B X / unit X) atTop (𝓝 b)) (hb : 0 < b) :
    Tendsto (fun X => 20 * (A X / B X) - 1) atTop (𝓝 (20 * (a / b) - 1)) := by
  apply (((hA.div hB hb.ne').const_mul 20).sub_const 1).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have t : 0 < unit X := div_pos (by positivity)
    (log_pos (by exact_mod_cast (show 1 < X by omega)))
  exact congrArg (fun r : ℝ => 20*r-1) (div_div_div_cancel_right₀ t.ne' (A X) (B X))

theorem even_limit {g : ℕ → ℝ} {v₃ v₄ : ℝ} (v : Volumes g v₃ v₄) :
    Tendsto (points g 0) atTop (𝓝 (20 * (log (101/99) / (log 4 + v₄)) - 1)) := by
  unfold points
  simp only [strict_even,loose_even]
  apply normalized _ _ v.close
  · simp only [add_div]
    exact v.pair.add v.four
  · exact add_pos_of_pos_of_nonneg (log_pos (by norm_num)) v.four_nonneg

theorem odd_limit {g : ℕ → ℝ} {v₃ v₄ : ℝ} (v : Volumes g v₃ v₄) :
    Tendsto (points g 1) atTop (𝓝 (20 * (1 / (1+v₃)) - 1)) := by
  unfold points
  simp only [strict_odd,loose_odd]
  apply normalized _ _ v.prime
  · simp only [add_div]
    exact v.prime.add v.triple
  · linarith only [v.triple_nonneg]

theorem opposite {g : ℕ → ℝ} {v₃ v₄ : ℝ} (v : Volumes g v₃ v₄) :
    limsup (points g 0) atTop < -0.711 ∧ 6.5 ≤ liminf (points g 1) atTop := by
  rw [(even_limit v).limsup_eq,(odd_limit v).liminf_eq]
  constructor
  · have u := coefficient
    unfold balancedCoefficient at u
    have h : 1.386 < log 4 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num
      linarith only [log_two_gt_d9]
    have t : log (101/99)/(log 4 + v₄) < 0.01445 := by
      rw [div_lt_iff₀ (by linarith only [h,v.four_nonneg])]
      linarith only [h,v.four_nonneg,u]
    linarith
  · have t : 0.375 ≤ 1/(1+v₃) := by
      rw [le_div_iff₀ (by linarith only [v.triple_nonneg])]
      linarith only [v.triple_le]
    linarith

#print axioms even_limit
#print axioms odd_limit
#print axioms opposite
end
end ShiftTest.ParityRows
