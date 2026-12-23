import ThinError

namespace GapTwo.Thin
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Real Finset Classical
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

theorem local_factor {r : ℝ} {q : ℕ} (a : 0 ≤ r) (h : 3 ≤ q) :
    1 - unit r q ≤ (1-Barrier.g q) * exp (3*r*(1/(q:ℝ))) := by
  have t : (3:ℝ) ≤ q := by exact_mod_cast h
  have v := sub_nonneg.mpr (Cof.g_lt h).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) v)
  unfold unit Barrier.g
  have d : (0:ℝ) < q - 1 := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left t a]

theorem relative {z r : ℝ} (p : 0 ≤ z) (a : 0 ≤ r) :
    density (Barrier.head z) r ≤
      Barrier.W z * exp (3*r * (∑ q ∈ Barrier.head z, 1/(q:ℝ))) := by
  rw [Barrier.W,Barrier.V,Finset.mul_sum,Real.exp_sum,←prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro q m
    obtain ⟨d,h⟩ := good p q m
    exact sub_nonneg.mpr ((unit_le a h).trans (Cof.g_lt d).le)
  exact fun q m => local_factor a (good p q m).1

theorem reciprocal : ∀ᶠ X : ℕ in atTop, primeReciprocalSum X ≤ 2 * Drift.scale X := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  have g := (tendsto_const_nhds (x:=A)).div_atTop logX
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop (1+B)),
    g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop 2] with X b v x
  have e := (abs_le.mp (h X x)).2
  change A / log X < 1 at v
  unfold Drift.scale at *
  linarith only [e,b,v]

theorem cost : ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ X →
    ∀ r : ℝ, 0 ≤ r → r * Drift.scale X ≤ 1 →
    density (Barrier.head z) r ≤ Barrier.W z * exp 6 := by
  filter_upwards [reciprocal] with X d
  intro z p x r a e
  have u : (Barrier.head z) ⊆ (range (X+1)).filter Nat.Prime := by
    intro q m
    obtain ⟨_,i,j⟩ := (Barrier.head_iff p).mp m
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (i.trans x))),j⟩
  have y : (∑ q ∈ Barrier.head z, 1/(q:ℝ)) ≤ primeReciprocalSum X :=
    sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => by positivity)
  have w : 0 ≤ Barrier.W z := Barrier.V_pos (fun q m => (good p q m).1)
  refine (relative p a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) w)
  linarith only [mul_le_mul_of_nonneg_left (y.trans d) a,e]

#print axioms cost
end
end GapTwo.Thin
