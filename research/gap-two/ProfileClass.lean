import ProfileComparison

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- For a fixed k, eventually every coefficient strictly below
0.34325 works. No uniform starting point in k or c. -/
def supply (v : ℕ → ℕ → ℕ) := ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 0.34325 →
    ∀ᶠ X : ℕ in atTop, c * Drift.scale X ^ k * forecast X / k.factorial ≤
    (bin X (v X) k:ℝ) + bin X (v X) (k+1)

theorem real_supply : supply (fun _ => degree) := by
  intro k h c w
  filter_upwards [asymptotic h w] with X u
  rw [two_bins,Nat.cast_add] at u
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),mul_comm _ (k.factorial:ℝ)]
  exact u

def deductionAt (m : ℕ) (r : ℝ) (j : ℕ) := if j = 0 then 0 else charge m r j

def omitted (X : ℕ) (tag : ℕ → ℕ) (m : ℕ) (r : ℝ) :=
   (bin X tag 0:ℝ) - extrapolate (sample X tag) m r

theorem all_columns (d X : ℕ) (tag : ℕ → ℕ) (r : ℝ) :
    omitted X tag (2*d+1) r = ∑ p ∈ primes X, deductionAt (2*d+1) r (tag p) := by
  have g : 0 < gain (2*d+1) := zero_lt_one.trans_le (gain_ge _)
  rw [omitted,sub_eq_add_neg,shortfall]
  simp only [bin,←sum_boole,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold deductionAt
  split
  next t =>
    rw [t,charge,at_pair,pow_zero]
    field_simp
    ring
  next => rw [zero_add]

theorem subset_price (d n X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (p : 0 ≤ r) :
    payment (Chen.penalty (2*d+1) r) (fun i => bin X tag (2*d+1+1+i)) n ≤
      omitted X tag (2*d+1) r := by
  let m := 2*d+1
  let W := (range n).image (m+1+·)
  let f := deductionAt m r
  have h (k : ℕ) : 0 ≤ f k := by
    unfold f deductionAt
    split
    next => exact le_rfl
    next h => exact (charge_bounds p m (by omega : 0 < k)).1
  have a : ∀ q ∈ primes X, tag q ∈ W ∪ (primes X).image tag :=
    fun q u => mem_union_right _ (mem_image_of_mem tag u)
  rw [all_columns,←sum_fiberwise_of_maps_to' a f]
  simp only [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=W) subset_union_left
    (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (h k)))
  rw [show W = (range n).image (m+1+·) from rfl,
    sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)]
  apply sum_le_sum
  intro i _
  rw [show f (m+1+i) = Chen.penalty m r i from if_neg (by omega : m+1+i ≠ 0),mul_comm]
  exact le_rfl


def near (s : ℕ → ℕ → ℕ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ → ℕ → ℝ, (∀ p j, |f p j| ≤ 1) →
    |statistic X (s X) f - statistic X degree f| ≤ δ * forecast X * log (X:ℝ)^ε

theorem unchanged : near (fun _ => degree) := by
  intro δ ε h _e
  filter_upwards [eventually_gt_atTop 1] with X x
  intro f _
  have z := Moving.positive x
  have w := Real.log_pos (by exact_mod_cast x : (1:ℝ) < X)
  rw [sub_self,abs_zero]
  positivity

/-- The coefficient has to work for every table with the same
number of starts, all the fixed adjacent bounds and all bounded
statistics at the precision specified in near. -/
def allowances (m : ℕ) (a : ℝ) : Set ℝ :=
  {b | ∀ s, supply s → near s →
    ∀ᶠ X : ℕ in atTop, b * resolution X < omitted X (s X) m (a/Drift.scale X)}

#print axioms real_supply
#print axioms all_columns
#print axioms subset_price
#print axioms unchanged
end
end GapTwo.Profile
