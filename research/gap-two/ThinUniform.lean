import ThinLoss

/-! A single constant and a single lower threshold on X work for
all multiplicities. For small panels use just the number of primes.
Their use forces k to be at least of order log X. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
noncomputable section

def e (k : ℕ) := (1:ℝ) / ((k:ℝ)+8)

theorem e_prop (k : ℕ) : 0 < e k ∧ e k ≤ 1/8 ∧ e k * k ≤ 1 := by
  have v := Nat.cast_nonneg (α:=ℝ) k
  unfold e
  refine ⟨by positivity,by gcongr;linarith,?_⟩
  field_simp
  linarith

theorem uniform_mass : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
    (∑ p ∈ primes X, factor (panel (e k) X) (discount X) (p+2)) ≤
      A * ((k:ℝ)+8) * forecast X := by
  obtain ⟨Z,z,w⟩ := any_panel
  have lz := Real.log_pos (show 1 < Z by linarith)
  have c := positive_c₂
  let A := budget 1 + log Z/c₂
  have p := bpos (e:=1) zero_lt_one
  have g : 0 < A := add_pos p (by positivity)
  refine ⟨A,g,?_⟩
  filter_upwards [w,band_limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with X t y u x
  intro k
  obtain ⟨a,b,_⟩ := e_prop k
  have m : 1 ≤ (k:ℝ)+8 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  by_cases d : Z ≤ cutoff (e k) X
  · refine (t _ a b d).trans (mul_le_mul_of_nonneg_right ?_ (Moving.positive x).le)
    have h : budget (e k) ≤ budget 1 * ((k:ℝ)+8) := by
      rw [budget,budget,e,div_div_eq_mul_div]
      simp only [div_eq_mul_inv]
      linarith only [m]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith))
  have xx : 1 < (X:ℝ) := by exact_mod_cast x
  have xp : 0 < (X:ℝ) := by linarith
  have r := Real.log_pos xx
  have v : log X ≤ log Z * ((k:ℝ)+8) := by
    have i := Real.log_le_log (by unfold cutoff;positivity) (le_of_not_ge d)
    rw [cutoff,Real.log_rpow xp,e,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at i
    exact i
  have h : log X / c₂ ≤ A * ((k:ℝ)+8) := by
    refine (div_le_div_of_nonneg_right v c.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.le) (by linarith)
  have s : ((primes X).card:ℝ) ≤ 2 * X / log X :=
    (le_div_iff₀ r).mpr ((div_lt_iff₀ xp).mp y).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Moving.positive x).le)
  have i : 0 ≤ discount X := inv_nonneg.mpr (by linarith)
  have j : discount X ≤ 1 := (inv_lt_one_of_one_lt₀ u).le
  refine le_trans ?_ (s.trans_eq (by rw [forecast];field_simp))
  exact sum_le_card_nsmul _ _ _ (fun _ _ => pow_le_one₀ i j) |>.trans_eq (by simp)

#print axioms uniform_mass
end
end GapTwo.Thin
