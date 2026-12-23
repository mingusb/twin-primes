import ReverseFinite

/-! The auxiliary scale t = floor(X^r)+1 fixes the cutoff, but the primes
being counted still lie in (X,2X]. The effective level is r*a. -/
namespace GapTwo.Left
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Filter Classical
open scoped Topology
noncomputable section

def auxSize (X : ℕ) (r : ℝ) := height X r

variable {r a θ ε : ℝ}

theorem below_level (hr : 0 < r) (ha : 6/11 < a) (hθ : r*a < θ) (u : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop,
      (sets (auxSize X r) (power (auxSize X r) a)).image modulus ⊆ low X θ := by
  have t := ((height_ratio hr).mul_const a).eventually (gt_mem_nhds hθ)
  filter_upwards [t,(height_limit hr).eventually (eventually_ge_atTop (3^9)),
    eventually_gt_atTop 1] with X h x b
  intro d hd
  obtain ⟨s,k,rfl⟩ := mem_image.mp hd
  have y : (1:ℝ) < X := by exact_mod_cast b
  have xx : (0:ℝ) < X := by linarith
  have j := Real.log_pos y
  have z : 0 < (auxSize X r:ℝ) := by
    unfold auxSize
    exact Nat.cast_pos.mpr (by omega)
  change log (auxSize X r) / log X * a < θ at h
  rw [div_mul_eq_mul_div,div_lt_iff₀ j] at h
  have mul : (auxSize X r:ℝ)^a ≤ (X:ℝ)^θ := by
    rw [Real.rpow_def_of_pos z,Real.rpow_def_of_pos xx]
    exact Real.exp_le_exp.mpr (by linarith only [h])
  have v := Barrier.support (θ:=a) x (by linarith) (fun _ => le_rfl) k
  have w := v.trans mul
  have e : (X:ℝ)^θ ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le y.le (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one _)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Survivor.pos k,Nat.cast_le.mp (w.trans e)⟩,odd k,w⟩

theorem finite_cost {X t : ℕ} {D : Finset ℕ → ℝ}
    (incl : (sets t D).image modulus ⊆ low X θ) :
    |∑ s ∈ sets t D, sign s * err X (modulus s)| ≤ cost X θ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have le : (∑ d ∈ (sets t D).image modulus, |err X d|) ≤ cost X θ :=
    sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => abs_nonneg _)
  rw [sum_image (Survivor.unique t D)] at le
  apply le_trans (le_of_eq ?_) le
  apply sum_congr rfl
  intro s _
  rw [abs_mul,sign]
  split <;> simp

theorem lower_count (hr : 0 < r) (ha : 6/11 < a) (h : r*a < 1/2) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      density (auxSize X r) (power (auxSize X r) a) * (primes X).card -
      ε * forecast X ≤ ((pre X (auxSize X r)).card:ℝ) := by
  obtain ⟨t,l,v⟩ := exists_between h
  have k : 0 ≤ t := (mul_pos hr (by linarith : 0 < a)).le.trans l.le
  filter_upwards [below_level hr ha l v,negligible k v e,eventually_ge_atTop 4] with X i q x
  have d := (abs_le.mp ((finite_cost i).trans q)).1
  exact (sub_eq_add_neg _ _).le.trans ((add_le_add le_rfl d).trans (normalized x _ _))

#print axioms below_level
#print axioms lower_count
end
end GapTwo.Left
