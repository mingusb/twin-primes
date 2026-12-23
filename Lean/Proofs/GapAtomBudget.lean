module
public import GapExponentialCells

@[expose] public section


/-! Rounded antiderivative weights suffice for every cell of the
empty-list integral, including the tail after the last grid point. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

theorem end_range {a j : ℕ} (size : a ≤ 7000000) (u : j ≤ 300) :
    endpoint a j ≤ (Y:ℝ) := by
  have t : (j:ℝ)*a ≤ 300*7000000 := by exact_mod_cast Nat.mul_le_mul u size
  unfold endpoint Y
  push_cast
  linarith only [t]

theorem rounded_down (a j : ℕ) :
    ((j*a/375:ℕ):ℝ) ≤ endpoint a j := by
  unfold endpoint
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<375)).mpr
    (by exact_mod_cast Nat.div_mul_le_self (j*a) 375)

theorem series_budget {p : Cubic} (v : Valid p) {a : ℕ} (ha : 0 < a) (size : a ≤ 7000000)
    {n j q : ℕ} (lo : j+n ≤ 300) (qq : weightAt j * Q ≤ (q:ℝ)) :
    15*(Q:ℝ)*(∫ t in endpoint a j..Y, decayCurve p a t) ≤ (a:ℝ)*(series p a n j q:ℝ) := by
  induction n generalizing j q with
  | zero =>
    have x : 0 ≤ endpoint a j := by unfold endpoint; positivity
    have r := from_left ha p x (end_range size lo)
      (b := 900*(K:ℝ)) fun _ h => ceiling v (x.trans h.1)
    rw [left_value ha] at r
    have k := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg Q)
    have z := mul_le_mul_of_nonneg_left qq (show (0:ℝ) ≤ 900*K*a by positivity)
    have w : 0 ≤ (Q:ℝ)*(900*K*a)*damping a Y :=
      mul_nonneg (by positivity) (exp_pos _).le
    rw [series]
    push_cast
    linarith only [z,w,k]
  | succ n ih =>
    have x : 0 ≤ endpoint a j := by unfold endpoint; positivity
    have s : endpoint a j ≤ endpoint a (j+1) := by
      unfold endpoint
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) a]
    have t := end_range size (show j+1 ≤ 300 by omega)
    have b := from_left ha p x s (b := (value p (j*a/375):ℝ))
      (fun _ h => majorant v ((rounded_down a j).trans h.1))
    rw [left_value ha,left_value ha] at b
    obtain ⟨y,z⟩ := rounding qq
    have result := ih (by omega : j+1+n ≤ 300) y
    have k := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg Q)
    have u := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ a* (value p (j*a/375):ℝ) by positivity)
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (decay_finite (a := a) p x s) (decay_finite p (x.trans s) t),series,Nat.cast_add,Nat.cast_mul]
    linarith only [result,k,u]

theorem atom_budget {p : Cubic} (v : Valid p) {a : ℕ} (ha : 0 < a) (size : a ≤ 7000000) :
    15*(∫ t in (0:ℝ)..Y, decayCurve p a t) ≤ (atom p a:ℝ) := by
  have init : weightAt 0 * Q ≤ (Q:ℝ) := by simp [weightAt]
  have l := series_budget v ha size (by decide : 0+300 ≤ 300) init
  rw [show endpoint a 0 = 0 by simp [endpoint]] at l
  have c := up_cast (a*series p a 300 0 Q) Q (by decide)
  rw [Nat.cast_mul] at c
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q by norm_num [Q])
  unfold atom
  linarith only [l,c]

#print axioms series_budget
#print axioms atom_budget

end
end PrimeWindows.Gap.Renewal
