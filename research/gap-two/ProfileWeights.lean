import ProfileRelabel

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def sample (X : ℕ) (tag : ℕ → ℕ) (t : ℝ) := ∑ p ∈ primes X, t ^ tag p
def charge (m : ℕ) (t : ℝ) (j : ℕ) := Lift.residual m j * t^j / gain m

theorem charges (m X : ℕ) (tag : ℕ → ℕ) (t : ℝ) :
    extrapolate (sample X tag) m t =
    (-1:ℝ)^m * ∑ p ∈ primes X, charge m t (tag p) := by
  induction m generalizing t with
  | zero => simp [extrapolate,sample,charge,Lift.residual,gain]
  | succ m ih =>
    rw [extrapolate,ih,ih]
    simp only [Finset.mul_sum,←sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro p _
    have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
    have u : 0 < (2:ℝ)^(m+1)-1 := (by positivity : 0 < (2:ℝ)^m).trans_le (Lift.step m)
    rw [charge,charge,charge,Lift.residual,gain,pow_succ (-1:ℝ),div_pow]
    field_simp
    ring

theorem shortfall (d X : ℕ) (tag : ℕ → ℕ) (r : ℝ) :
    -extrapolate (sample X tag) (2*d+1) r =
    ∑ p ∈ primes X, charge (2*d+1) r (tag p) := by
  rw [charges,pow_succ (-1:ℝ),pow_mul]
  norm_num

theorem charge_bounds {r : ℝ} (u : 0 ≤ r) (m : ℕ) {j : ℕ} (p : 0 < j) :
    0 ≤ charge m r j ∧ charge m r j ≤ r^j := by
  have w := gain_ge m
  exact ⟨div_nonneg (mul_nonneg (unit m p).1 (pow_nonneg u j)) (zero_le_one.trans w),
    (div_le_self (mul_nonneg (unit m p).1 (pow_nonneg u j)) w).trans
      (mul_le_of_le_one_left (pow_nonneg u _) (unit m p).2)⟩

theorem late_labels {r : ℝ} (u : 0 ≤ r) (v : 2*r ≤ 1) (m X : ℕ)
    {R : Finset ℕ} (l : R ⊆ primes X) :
    ∑ p ∈ R, charge m r (carry X p) ≤ Soft.mass (2*r) X / 2^depth X := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  unfold Soft.mass Tail.total
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => by positivity))
  intro p _
  have h := (charge_bounds u m (by unfold carry;omega : 0 < carry X p)).2
  refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show depth X ≤ carry X p by unfold carry;omega)) (by positivity) (by positivity)).trans ?_
  rw [←mul_pow,mul_comm r]
  exact pow_le_pow_of_le_one (by positivity) v (le_max_right _ (degree p))

#print axioms charges
#print axioms shortfall
#print axioms charge_bounds
#print axioms late_labels
end
end GapTwo.Profile
