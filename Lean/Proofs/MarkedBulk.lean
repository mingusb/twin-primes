module
public import MarkedTally

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
noncomputable section

theorem price : ∀ᶠ X : ℕ in atTop, Thin.C * Barrier.V (big X) * (primes X).card ≤
    5.57 * Sharp.size X := by
  have cp := Thin.kpos
  have c := Thin.Cpos
  have t := (Barrier.W_limit.comp grow).eventually
    (gt_mem_nhds (show Barrier.K < 1.001 * Barrier.K by linarith))
  filter_upwards [t,band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.001)),
    eventually_gt_atTop 1] with X v s x
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith
  have xl := Real.log_pos xp
  change Barrier.W (z X) * log ((X:ℝ)^(1/4.001:ℝ)) < 1.001*Barrier.K at v
  rw [Real.log_rpow px,one_div,inv_mul_eq_div,←mul_div_assoc,div_lt_iff₀ (by norm_num)] at v
  have h : Thin.C * Barrier.V (big X) ≤ 5.56 / log X := by
    rw [le_div_iff₀ xl]
    change Thin.C * Barrier.W (z X) * log X ≤ 5.56
    linarith only [mul_lt_mul_of_pos_left v c,Tilt.coeff]
  have p : ((primes X).card:ℝ) ≤ 1.001 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  refine (mul_le_mul h p (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [Sharp.size]
  field_simp
  norm_num

theorem line : ∀ᶠ X : ℕ in atTop, ∀ S ⊆ big X,
    ((cell (big X) S X).card:ℝ) ≤ 5.57*Sharp.size X * cost S + err X (D X) (big X) S := by
  obtain ⟨z₀,w⟩ := Switch.estimate
  filter_upwards [price,grow.eventually (eventually_ge_atTop z₀),
    grow.eventually (eventually_ge_atTop 2)] with X g t b
  have h : Tail.Good (big X) := Thin.panel_good _ _
  have f : z X < (D X:ℝ) := by
    refine lt_of_le_of_lt (show z X ≤ (z X)^2 by nlinarith) ?_
    unfold D Thin.level
    push_cast
    exact Nat.lt_floor_add_one _
  have d : 1 < D X := by exact_mod_cast (show (1:ℝ) < D X by linarith)
  have u : ∀ q ∈ big X, q < D X := fun q v => Nat.cast_lt.mp
    (((Barrier.head_iff (by linarith : 0 ≤ z X)).mp v).2.1.trans_lt f)
  intro S l
  have p : 0 ≤ cost S := by
    apply prod_nonneg
    intro q m
    have r : (3:ℝ) ≤ q := by exact_mod_cast (h _ (l m)).1
    exact one_div_nonneg.mpr (by linarith)
  exact (major h l d u (w (z X) t b _ sdiff_subset)).trans
    (add_le_add (mul_le_mul_of_nonneg_right g p) le_rfl)

theorem subtotal (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * bulk j X ≤ 5.58 * Sharp.size X * Drift.scale X ^ j := by
  filter_upwards [line,charge j,mass j,eventually_ge_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop 1)] with X h b p x l
  have u : small j X ⊆ big X := nest x (by norm_num) (by
    unfold divisor;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have e := sum_le_sum (s:=subsets j X) (fun S m => h S ((mem_powersetCard.mp m).1.trans u))
  have a : 0 ≤ Sharp.size X := by unfold Sharp.size; positivity
  rw [sum_add_distrib,←Finset.mul_sum] at e
  have q : forecast X ≤ 1.5 * Sharp.size X := by
    rw [forecast,Sharp.size,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith only [Tilt.twin]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) j.factorial)).trans ?_
  have r := mul_le_mul_of_nonneg_left p a
  have y := mul_le_mul_of_nonneg_left (one_le_pow₀ l (n:=j)) a
  linarith only [r,b,q,y,a]

#print axioms subtotal
end
end GapTwo.Ford
