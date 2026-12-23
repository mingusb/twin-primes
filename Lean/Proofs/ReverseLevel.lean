module
public import ReverseFinite

@[expose] public section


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



#print axioms below_level
end
end GapTwo.Left
