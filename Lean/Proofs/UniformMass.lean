module
public import LogScale

@[expose] public section


/-! The weighted order bound, uniform for 1 ≤ m ≤ N. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem room {u : ℝ} (h : 4096 ≤ u) : 192*u^2 ≤ exp (3*u/4) := by
  have e := reserve (v:=u/2) (by linarith)
  have a : 1 ≤ u := by linarith
  apply le_trans _ (exp_le_exp.mpr (show u/2 ≤ 3*u/4 by linarith))
  linarith only [e,pow_le_pow_right₀ a (by decide : 2 ≤ 3),sq_nonneg u]

theorem Budget.uniform {m A j : ℕ} {u q : ℝ} (b : Budget u q) (hm : 0 < m)
    (h : log m ≤ exp u) (ha : 1 < A) (sz : A ≤ 2^j) (pj : 0 < j)
    (size : (j:ℝ) ≤ (exp u)^2) {t : Finset ℕ} (ht : ∀ n ∈ t, n ≠ 0 ∧ period A n = m) :
    ∑ n ∈ t, (n:ℝ)^(q/2-1) ≤ exp (exp u/(16*u)) := by
  have big := b.high
  have hi := b.narrow
  have hq := b.positive
  have up : 0 < u := by linarith
  have ords := order_mass ha sz pj (r:=q/2) (by positivity) (by linarith) hm ht
  rw [show 2*(q/2)=q by ring] at ords
  apply ords.trans
  apply exp_le_exp.mpr
  have a := factor_load hm h (by linarith) hq (by linarith) b.small b.price b.tiny
  have e : 1/(q/2) + 1 ≤ 3*u := by
    apply add_le_of_le_sub_right
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [b.depth,hi]
  have js : (j:ℝ)^(q/2) ≤ exp (u/8) := by
    have t : (j:ℝ) ≤ exp (u+u) := by
      rw [exp_add,←sq]
      exact size
    apply (rpow_le_rpow (by positivity) t (by positivity : 0 ≤ q/2)).trans
    rw [rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    nlinarith
  calc
    _ ≤ 4 * (3*u * exp (u/4)) := by
      have h : exp (u/8)*exp (u/8) = exp (u/4) := by
        rw [← exp_add]; congr 1; ring
      rw [← h,←mul_assoc (3*u)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul e js (by positivity) (by positivity))
         (exp_le_exp.mpr (by linarith only [a])) (by positivity) (by positivity))
        (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      have d := mul_le_mul_of_nonneg_right (room big) (exp_pos (u/4)).le
      rw [←exp_add,show 3*u/4+u/4 = u by ring] at d
      linarith only [d]

#print axioms Budget.uniform

end
end SingleBase.Pom
