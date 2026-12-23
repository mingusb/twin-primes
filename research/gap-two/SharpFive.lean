import SharpMass

/-! Remove Z from the leading constant. If X^(1/(k+8)) < Z then
log X < (k+8) log Z. Once log log X ≥ log Z and k ≥ 2, even the
trivial upper bound by the number of prime starts suffices. -/
namespace GapTwo.Sharp
open Strip Strip.Survivor.Ordinary Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem five : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    ((Tail.few X k).card:ℝ) ≤ 5 * ((k:ℝ)+8) * size X * (Drift.scale X)^(k-1) := by
  obtain ⟨Z,z,w⟩ := upper
  have t : Tendsto (Thin.cutoff (Thin.e 1)) atTop atTop := tendsto_power (Thin.e_prop 1).1
  filter_upwards [w,band_limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop (log Z)),t.eventually (eventually_ge_atTop Z)]
      with X g i v x l f
  intro k k1
  obtain ⟨a,_,ek⟩ := Thin.e_prop k
  have r : 0 < Drift.scale X := by linarith
  by_cases d : Z ≤ Thin.cutoff (Thin.e k) X
  · have u : 0 ≤ Thin.discount X := inv_nonneg.mpr r.le
    have b : Thin.discount X ≤ 1 := (inv_lt_one_of_one_lt₀ v).le
    have j : ((Tail.few X k).card:ℝ) * Thin.discount X ^ (k-1) ≤ 5*((k:ℝ)+8)*size X := by
      rw [←nsmul_eq_mul,←sum_const]
      refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg u _)).trans (g k d))
      intro p m
      obtain ⟨b0,q⟩ := mem_filter.mp m
      have h := (mem_Ioc.mp (mem_filter.mp b0).1).1
      have y := Thin.omitted x ek a (by omega : X < p+2) q
      exact pow_le_pow_of_le_one u b
        (show (Tail.hit (Thin.panel (Thin.e k) X) (p+2)).card ≤ k-1 by omega)
    rwa [Thin.discount,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at j
  have m : k ≠ 1 := fun y => d (y.symm ▸ f)
  have xx : 1 < (X:ℝ) := by exact_mod_cast x
  have xp : 0 < (X:ℝ) := by linarith
  have y := Real.log_pos xx
  have b : log X ≤ (Drift.scale X)^(k-1) * ((k:ℝ)+8) := by
    have j := Real.log_le_log (by unfold Thin.cutoff;positivity) (le_of_not_ge d)
    rw [Thin.cutoff,Real.log_rpow xp,Thin.e,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at j
    have q : Drift.scale X ≤ Drift.scale X ^ (k-1) := le_self_pow₀ v.le (by omega)
    exact j.trans (mul_le_mul_of_nonneg_right (l.trans q) (by positivity))
  have s : ((primes X).card:ℝ) ≤ 2 * X / log X :=
    (le_div_iff₀ y).mpr ((div_lt_iff₀ xp).mp i).le
  have c : (Tail.few X k).card ≤ (primes X).card := card_le_card (filter_subset _ _)
  refine (Nat.cast_le.mpr c).trans (s.trans ?_)
  rw [size]
  field_simp
  linarith only [b,y]

#print axioms five
end
end GapTwo.Sharp
