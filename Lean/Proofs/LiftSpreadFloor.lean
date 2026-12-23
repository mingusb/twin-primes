module
public import LiftNoisy

@[expose] public section


namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

def diffMass (m X : ℕ) (r : ℝ) := ∑ p ∈ primes X, change m r p

theorem lead_pos (m : ℕ) : 0 < residual m (m+1) :=
  pos_of_mul_pos_left ((lead m).symm ▸ (zero_lt_one.trans_le (gain_ge m))) (by positivity)

theorem spread_point {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1)
    {m K j : ℕ} (t : m+1 ≤ K) (v : K ≤ j) (g : j ≤ K+2) :
    residual m (m+1) * r^(K+2) / 2 ≤ residual m j * r^j * (1-node j) := by
  have q : node j ≤ 1/2 := by
    simpa [node] using (node_mono (show 1 ≤ j by omega))
  rw [div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul (residual_increases (by omega) (by omega))
    (pow_le_pow_of_le_one a b g) (by positivity) (unit m (by omega : 0 < j)).1)
    (by linarith only [q]) (by norm_num) (mul_nonneg (unit m (by omega : 0 < j)).1 (by positivity))

def priceSpread (m K : ℕ) (r : ℝ) := residual m (m+1)*r^(K+2)/2

theorem spread_floor {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1)
    {m K : ℕ} (l : m+1 ≤ K) (X : ℕ) :
    ((Pool.survivors K X).card:ℝ) * priceSpread m K r ≤ diffMass m X r := by
  rw [←nsmul_eq_mul,←sum_const,diffMass]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => change_pos a))
  intro p v
  obtain ⟨_,t,h⟩ := mem_filter.mp v
  have u : ¬ (p+2).Prime := by
    intro s
    have := cardFactors_apply_prime s
    omega
  rw [change,if_neg u,degree]
  exact spread_point a b l (by omega) (by omega)

theorem spread_low {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) (m K X : ℕ) :
    diffMass m X (r/2) ≤ ((Tail.few X (K+1)).card:ℝ) + node (K+1) * diffMass m X r := by
  simp only [diffMass,Tail.few,←sum_boole,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  split
  next _ =>
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (node_pos _).le (change_pos a))
    rw [change]
    split
    · norm_num
    next h =>
      refine mul_le_one₀ (mul_le_one₀ (unit m (index h)).2
        (pow_nonneg (by positivity) _) (pow_le_one₀ (by positivity) (by linarith))) ?_ ?_
      · exact sub_nonneg.mpr (node_lt (index h)).le
      exact sub_le_self _ (node_pos _).le
  next v =>
    rw [zero_add,change_shrinks,mul_comm (node _)]
    exact mul_le_mul_of_nonneg_left (node_mono (by unfold degree;omega)) (change_pos a)

#print axioms spread_floor
#print axioms spread_low
end
end GapTwo.Lift
