module
public import TiltConst

@[expose] public section


namespace GapTwo.Tilt
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
noncomputable section

def height (m : ℝ) (X : ℕ) := Thin.cutoff (1/m) X
def sample (m : ℝ) (X : ℕ) := Thin.panel (1/m) X
def mass (m r : ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, Thin.factor (sample m X) r (p+2)

theorem upper : ∃ Z : ℝ, 2 ≤ Z ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℝ,
    4.001 ≤ m → Z ≤ height m X → ∀ r : ℝ, 0 ≤ r → r < 1 →
    mass m r X ≤ 1.4 * m * exp (r*Drift.scale X) * Sharp.size X := by
  obtain ⟨z₀,w⟩ := Thin.fullAt
  have cp := Thin.kpos
  have c := Thin.Cpos
  obtain ⟨z₁,J⟩ := eventually_atTop.mp
    (Barrier.W_limit.eventually (gt_mem_nhds (show Barrier.K < 1.001*Barrier.K by linarith)))
  refine ⟨max 2 (max z₀ z₁),le_max_left _ _,?_⟩
  filter_upwards [w,band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.001)),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1]
      with X g s l x
  intro m h t r a b
  have mp : 0 < m := by linarith
  obtain ⟨y0,l0⟩ := max_le_iff.mp t
  obtain ⟨j,i⟩ := max_le_iff.mp l0
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith
  have xl := Real.log_pos xp
  have z : (height m X)^2 ≤ (X:ℝ)^(0.4999:ℝ) := by
    rw [height,Thin.cutoff,←Real.rpow_mul_natCast px.le]
    refine Real.rpow_le_rpow_of_exponent_le xp.le ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ mp]
    push_cast
    linarith
  have f := g _ j y0 z r a b
  have v := J _ i
  have q : Barrier.W (height m X) * log X ≤ 1.001*Barrier.K*m := by
    change Barrier.W (height m X) * log ((X:ℝ)^(1/m)) < 1.001*Barrier.K at v
    rw [Real.log_rpow px,one_div,inv_mul_eq_div,←mul_div_assoc,div_lt_iff₀ mp] at v
    exact v.le
  have u := price (by linarith only [y0] : 0 ≤ height m X) a b.le xp (by linarith) q
  have p : ((primes X).card:ℝ) ≤ 1.001 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  have d := mul_le_mul ((le_div_iff₀ xl).mpr u) p (Nat.cast_nonneg _) (by positivity)
  refine (f.trans (add_le_add d le_rfl)).trans ?_
  have one := (Real.one_le_exp (mul_nonneg a l.le))
  have four : 4 ≤ m * exp (r*Drift.scale X) :=
    (show 4 ≤ m by linarith).trans (le_mul_of_one_le_right mp.le one)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show 1.39*m*exp (r*Drift.scale X)*1.001 + 0.001*(2*c₂) ≤
      1.4*m*exp (r*Drift.scale X) by linarith only [four,twin])
    (by unfold Sharp.size;positivity : 0 ≤ Sharp.size X))
  rw [forecast,Sharp.size]
  field_simp

#print axioms upper
end
end GapTwo.Tilt
