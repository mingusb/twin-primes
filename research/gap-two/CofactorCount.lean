import CofactorFinite

namespace GapTwo.Cof
open Strip Strip.Survivor Finset Real Filter Classical GapTwo.Left
noncomputable section

variable {X Q : ℕ}

theorem cheap (h : 0 < Q) (o : Odd Q) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |noise Q X| ≤ ε * forecast X := by
  filter_upwards [below_level (r:=0.801) (a:=0.624) (θ:=0.4999)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    power_gap (C:=(Q:ℝ)) (by norm_num : (0.4999:ℝ)<0.49995),
    distribution (θ:=0.49995) (by norm_num) (by norm_num) 0 e,
    eventually_ge_atTop 1] with X u v g x
  rw [pow_zero,one_mul] at g
  let P := sets (Quad.cut X) (D X)
  let f := fun s => Q * modulus s
  have i : Set.InjOn f ↑P := by
    intro s a t b k
    exact Survivor.unique _ _ a b (Nat.eq_of_mul_eq_mul_left h k)
  have incl : P.image f ⊆ low X 0.49995 := by
    intro d m
    obtain ⟨s,w,rfl⟩ := mem_image.mp m
    have t := u (mem_image.mpr ⟨s,w,rfl⟩)
    obtain ⟨a,b,c⟩ := mem_filter.mp t
    have j : (f s:ℝ) ≤ (X:ℝ)^(0.49995:ℝ) := by
      rw [show f s = Q * modulus s by rfl,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)).trans v
    have l : f s ≤ X := Nat.cast_le.mp (j.trans (Real.rpow_le_self_of_one_le
      (Nat.one_le_cast.mpr x) (by norm_num)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h (mem_Icc.mp a).1,l⟩,o.mul b,j⟩
  have z : (∑ d ∈ P.image f, |remainder X d|) ≤ smallError X 0.49995 :=
    sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => abs_nonneg _)
  rw [sum_image i] at z
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (z.trans g))
  apply sum_le_sum
  intro s _
  unfold f
  rw [abs_mul,sign]
  split <;> simp

theorem supply (h : 0 < Q) (o : Odd Q) :
    ∀ᶠ X : ℕ in atTop, (1 / (2 * Q:ℝ)) * forecast X < ((rows Q X).card:ℝ) := by
  have q : 0 < (Q:ℝ) := Nat.cast_pos.mpr h
  have u : 0 < (Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h)
  filter_upwards [cheap h o (show 0 < 1 / (2 * Q:ℝ) by positivity),main,
    eventually_ge_atTop (2*Q)] with X b p x
  have c := positive_c₂
  have k : 0 ≤ forecast X := by unfold forecast;positivity
  have l := (div_le_div_of_nonneg_left k u (Nat.cast_le.mpr (Nat.totient_le Q))).trans_lt
    (div_lt_div_of_pos_right (p Q) u)
  have t : forecast X / Q = 2 * (1 / (2 * Q:ℝ)) * forecast X := by field_simp
  linarith only [t,l,normalized h x,(abs_le.mp b).1]

#print axioms supply
end
end GapTwo.Cof
