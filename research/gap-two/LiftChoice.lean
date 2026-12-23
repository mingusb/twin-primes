import LiftVariance

/-! A lower bound adapted to the observed distribution. At an odd
order the residuals live on a discrete geometric grid. A quadratic
with consecutive roots on that grid is nonnegative at every node. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def node (j : ℕ) := (1:ℝ) / 2^j

theorem node_pos (j : ℕ) : 0 < node j := by unfold node; positivity
theorem node_lt {j : ℕ} (p : 0 < j) : node j < 1 := by
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) p.ne')
theorem node_mono : Antitone node :=
  fun _ _ l => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) l)
theorem node_next (j : ℕ) : node (j+1) = node j / 2 := by
  unfold node;rw [pow_succ,div_div]

theorem no_between (j k : ℕ) : 0 ≤ (node j - node k)*(node j - node (k+1)) := by
  rcases le_or_gt j k with a|a
  · exact mul_nonneg (sub_nonneg.mpr (node_mono a)) (sub_nonneg.mpr (node_mono (by omega)))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (node_mono a.le))
    (sub_nonpos.mpr (node_mono a))

/-- A linear combination on a triple of consecutive estimates. -/
def blend (a b x y z : ℝ) := (z-(a+b)*y+a*b*x)/((1-a)*(1-b))

def adaptive (d k X : ℕ) (r : ℝ) :=
    blend (node k) (node (k+1)) (estimate (2*d+1) r X)
      (estimate (2*d+1) (r/2) X) (estimate (2*d+1) (r/2/2) X)

theorem blend_linear (a b w x y z : ℝ) :
    (1-a)*(1-b)*w - (z-(a+b)*y+a*b*x) =
      (w-z) - (a+b)*(w-y) + a*b*(w-x) := by ring

theorem ordinary {d X : ℕ} {r : ℝ} :
    adaptive d (2*d+2) X r = estimate (2*(d+1)+1) r X := by
  let j := 2*d+2
  have p : 0 < (2:ℝ)^j - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (show j ≠ 0 by unfold j; omega))
  have q : 0 < (2:ℝ)^(j+1) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  rw [adaptive,blend,node,node,show 2*(d+1)+1 = (2*d+2)+1 by omega]
  have e (m : ℕ) (t : ℝ) : estimate (m+1) t X =
      (2^(m+1)*estimate m (t/2) X-estimate m t X)/(2^(m+1)-1) := by
    unfold estimate;rw [extrapolate]
  rw [e (2*d+2),e (2*d+1),e (2*d+1)]
  have u := node_lt (show 0 < 2*d+2 by omega)
  have v := node_lt (show 0 < 2*d+2+1 by omega)
  unfold node at u v
  unfold j at p q
  field_simp
  ring

theorem one_node {r : ℝ} (p : 0 ≤ r) (m j k : ℕ) (v : 0 < j) :
    0 ≤ residual m j * (r/2/2)^j - (node k+node (k+1)) * (residual m j * (r/2)^j)
      + node k * node (k+1) * (residual m j * r^j) := by
  have h := mul_nonneg (mul_nonneg (unit m v).1 (pow_nonneg p j)) (no_between j k)
  refine h.trans_eq ?_
  simp only [div_pow]
  unfold node
  ring

theorem valid {r : ℝ} {k : ℕ} (p : 0 ≤ r) (l : 0 < k) (d X : ℕ) :
    adaptive d k X r ≤ ((Soft.twins X).card:ℝ) := by
  have a := sub_pos.mpr (node_lt l)
  have b := sub_pos.mpr (node_lt (show 0 < k+1 by omega))
  rw [adaptive,blend,div_le_iff₀ (mul_pos a b),mul_comm ((Soft.twins X).card:ℝ),←sub_nonneg,
    blend_linear,difference,difference,difference,←mul_div_assoc,←mul_div_assoc,←sub_div,←add_div]
  refine div_nonneg ?_ (zero_le_one.trans (gain_ge _))
  simp only [debt,Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_nonneg
  intro y _
  by_cases w : (y+2).Prime
  · simp [w]
  simp only [if_neg w]
  exact one_node p _ _ _ (index w)

#print axioms ordinary
#print axioms valid
end
end GapTwo.Lift
