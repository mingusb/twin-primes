module
public import SharpFive

@[expose] public section


/-! Use the actual sieve product to normalize arbitrary thinnings.
The entire local cost can be bounded without an unknown Mertens constant. -/
namespace GapTwo.Tilt
open Strip Strip.Survivor Filter Finset Real Classical
noncomputable section

def gain (q : ℕ) : ℝ := 1/((q:ℝ)-2) - 1/((q:ℝ)-1)
def S (z : ℝ) := ∑ q ∈ Barrier.head z, 1/((q:ℝ)-2)

theorem telescopes (n : ℕ) :
    (∑ q ∈ Icc 3 (n+2), gain q) = 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,Finset.sum_Icc_succ_top (by omega),ih,gain]
    push_cast
    rw [show (n:ℝ)+2+1-2 = n+1 by ring,show (n:ℝ)+2+1-1 = n+1+1 by ring]
    ring

theorem strict {z : ℝ} (a : 0 ≤ z) : 0 < Barrier.W z :=
  Finset.prod_pos (fun _ m => sub_pos.mpr (Cof.g_lt (Thin.good a _ m).1))

theorem compare {z : ℝ} (a : 0 ≤ z) : S z + log (Barrier.W z) ≤ 1 := by
  have h : Barrier.head z ⊆ Icc 3 (⌊z⌋₊+2) := by
    intro q m
    obtain ⟨u,v⟩ := mem_Icc.mp (mem_filter.mp m).1
    exact mem_Icc.mpr ⟨u,by omega⟩
  have b : (∑ q ∈ Barrier.head z, gain q) ≤ ∑ q ∈ Icc 3 (⌊z⌋₊+2), gain q := by
    refine sum_le_sum_of_subset_of_nonneg h ?_
    intro q m _
    have t : (3:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp m).1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [telescopes] at b
  refine le_trans ?_ (b.trans (sub_le_self _ (by positivity)))
  rw [S,Barrier.W,Barrier.V,Real.log_prod (fun q m =>
    (sub_pos.mpr (Cof.g_lt (Thin.good a q m).1)).ne'),←sum_add_distrib]
  apply sum_le_sum
  intro q m
  have d := Real.log_le_sub_one_of_pos (sub_pos.mpr (Cof.g_lt (Thin.good a q m).1))
  rw [gain,one_div ((q:ℝ)-1)]
  unfold Barrier.g at *
  linarith only [d]

theorem product {z r : ℝ} (a : 0 ≤ z) (p : 0 ≤ r) :
    Thin.density (Barrier.head z) r ≤ Barrier.W z * exp (r*S z) := by
  rw [S,Barrier.W,Barrier.V,Finset.mul_sum,Real.exp_sum,←prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro q m
    obtain ⟨d,hq⟩ := Thin.good a q m
    exact sub_nonneg.mpr ((Thin.unit_le p hq).trans (Cof.g_lt d).le)
  exact fun q m => Sharp.factor (Thin.good a q m).1

theorem cost {z r v : ℝ} {X : ℕ} (a : 0 ≤ z) (p : 0 ≤ r) (b : r ≤ 1)
    (x : 1 < (X:ℝ)) (w : Barrier.W z * log X ≤ v) (u : exp 1 ≤ v) :
    Thin.density (Barrier.head z) r * log X ≤ v * exp (r*Drift.scale X) := by
  have m := Real.log_pos x
  refine (mul_le_mul_of_nonneg_right (product a p) m.le).trans ?_
  rw [mul_right_comm]
  rcases le_total (S z) (Drift.scale X) with h|h
  · exact mul_le_mul w (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h p))
      (exp_pos _).le ((exp_pos _).le.trans u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (exp_pos _).le)
  rw [←Real.exp_log (mul_pos (strict a) m),←Real.exp_add,←Real.exp_add,Real.exp_le_exp,
    Real.log_mul (strict a).ne' m.ne']
  unfold Drift.scale at *
  linarith only [compare a,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]

#print axioms cost
end
end GapTwo.Tilt
