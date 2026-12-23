import MirrorEuler

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem partial_bounds {D : ℕ} (d : 2 ≤ D) :
    (1-1/(D:ℝ))*partialC D ≤ c₂ ∧ c₂ ≤ partialC D := by
  have a : ∀ᶠ n : ℕ in atTop, (1-1/(D:ℝ))*partialC D ≤ (1-1/(n:ℝ))*partialC n ∧
      partialC n ≤ partialC D := by
    refine eventually_atTop.mpr ⟨D,fun n h => ?_⟩
    induction n,h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n h ih =>
      have s := product_step (d.trans h)
      rw [Nat.cast_add,Nat.cast_one]
      exact ⟨ih.1.trans s.2,s.1.trans ih.2⟩
  have b : Tendsto (fun n : ℕ => (1-1/(n:ℝ))*partialC n) atTop (𝓝 c₂) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_sub 1).mul product_limit
  exact ⟨ge_of_tendsto b (a.mono fun _ j => j.1),
    le_of_tendsto product_limit (a.mono fun _ j => j.2)⟩

theorem scale_bound {D : ℕ} (d : 4 ≤ D) :
    |2*c₂*total D - log D| ≤ 3 := by
  obtain ⟨u,v⟩ := partial_bounds (by omega : 2 ≤ D)
  have a : (4:ℝ) ≤ D := by exact_mod_cast d
  have p : 0 < (D:ℝ) := by linarith
  have w : 0 ≤ total D := zero_le_one.trans (total_ge (by omega))
  obtain ⟨l,r⟩ := endpoints D
  have e := budget D
  have i : log D ≤ span D := log_le_log p (by linarith)
  have k : span D - log D ≤ 1/(D:ℝ) := by
    rw [span,←log_div (by positivity) p.ne']
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp;ring)
  have x : 1/(D:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) a
  have y : 1/(D:ℝ) * log D ≤ 1 := by
    rw [one_div,inv_mul_le_iff₀ p]
    linarith [Real.log_le_sub_one_of_pos p]
  have b : log D - 1.6 ≤ 2 * partialC D * total D := by
    rw [partialC];linarith only [l,e,i,Real.log_three_lt_d9]
  rw [abs_le]
  constructor
  · have j := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-1/(D:ℝ))
    linarith only [mul_le_mul_of_nonneg_right u w,j,y,one_div_pos.mpr p]
  · rw [← show partialC D = factor (Barrier.head D) from rfl] at r
    linarith only [mul_le_mul_of_nonneg_right v w,r,k,x,Real.log_two_lt_d9]

#print axioms partial_bounds
#print axioms scale_bound
end
end GapTwo.Mirror
