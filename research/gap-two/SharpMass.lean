import SharpLocal

/-! An explicit leading constant. The unknown sieve cutoff Z will
only affect how far out the inequality applies. -/
namespace GapTwo.Sharp
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Real Finset Classical
noncomputable section

def size (X : ℕ) : ℝ := X / (log X)^2

theorem algebra {n : ℝ} (h : 8 ≤ n) :
    Thin.C * (1.01 * Barrier.K * n * 3) * 1.01 + 2*c₂ ≤ 5 * n := by
  linarith only [mul_le_mul_of_nonneg_right coefficient (show 0 ≤ n by linarith),
    twin_constant,h]

theorem upper : ∃ Z : ℝ, 2 ≤ Z ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
    Z ≤ Thin.cutoff (Thin.e k) X →
    (∑ p ∈ primes X, Thin.factor (Thin.panel (Thin.e k) X) (Thin.discount X) (p+2)) ≤
      5 * ((k:ℝ)+8) * size X := by
  obtain ⟨z₀,w⟩ := Thin.full
  have cp := Thin.kpos
  have c := Thin.Cpos
  obtain ⟨z₁,J⟩ := eventually_atTop.mp
    (Barrier.W_limit.eventually (gt_mem_nhds (show Barrier.K < 1.01*Barrier.K by linarith)))
  refine ⟨max 2 (max z₀ z₁),le_max_left _ _,?_⟩
  filter_upwards [w,cost,band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.01)),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
      with X g j s m x
  intro k r0
  obtain ⟨h,u,_⟩ := Thin.e_prop k
  let y := Thin.e k
  obtain ⟨y0,l0⟩ := max_le_iff.mp r0
  obtain ⟨l,i⟩ := max_le_iff.mp l0
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith only [xp]
  have xl := Real.log_pos xp
  have u0 : Thin.cutoff y X ≤ X := Real.rpow_le_self_of_one_le xp.le (by unfold y;linarith)
  have z : (Thin.cutoff y X)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    rw [Thin.cutoff,←Real.rpow_mul_natCast px.le]
    exact Real.rpow_le_rpow_of_exponent_le xp.le (by unfold y;push_cast;linarith)
  have r : 0 < Drift.scale X := by linarith
  have b : 0 ≤ Thin.discount X := inv_nonneg.mpr r.le
  have f := g _ l y0 z _ b (inv_lt_one_of_one_lt₀ m)
  have o := j _ (by linarith only [y0] : 0 ≤ Thin.cutoff y X) u0
  have v := J _ i
  have q : Barrier.W (Thin.cutoff y X) ≤ 1.01*Barrier.K*((k:ℝ)+8)/log X := by
    change Barrier.W (Thin.cutoff y X) * log ((X:ℝ)^y) < 1.01*Barrier.K at v
    rw [Real.log_rpow px,show y = Thin.e k by rfl,Thin.e,one_div,inv_mul_eq_div,←mul_div_assoc,
      div_lt_iff₀ (by positivity)] at v
    apply (le_div_iff₀ xl).mpr
    simpa only [y,Thin.e,one_div] using v.le
  have p : ((primes X).card:ℝ) ≤ 1.01 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  have a := o.trans (mul_le_mul_of_nonneg_right q (by norm_num : (0:ℝ) ≤ 3))
  have t := mul_le_mul (mul_le_mul_of_nonneg_left a c.le) p (Nat.cast_nonneg _) (by positivity)
  refine (f.trans (add_le_add t le_rfl)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (algebra (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 8 ≤ (k:ℝ)+8))
    (by unfold size;positivity : 0 ≤ size X))
  rw [forecast,size]
  field_simp

#print axioms upper
end
end GapTwo.Sharp
