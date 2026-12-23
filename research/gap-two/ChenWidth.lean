import ChenFloor

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

def resolution (X : ℕ) := forecast X / Drift.scale X
def poolCost (k : ℕ) : ℝ := 2^(k+1) * (k.factorial:ℝ) / 0.171624

theorem poolCost_pos (k : ℕ) : 0 < poolCost k := by
  have h : 0 < k.factorial := Nat.factorial_pos _
  unfold poolCost
  positivity

theorem poolCost_mono : Monotone poolCost := by
  intro k j h
  exact div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h))
    (Nat.cast_le.mpr (Nat.factorial_le h)) (by positivity) (by positivity)) (by norm_num)

theorem rich_pair (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∃ j ∈ Icc k (k+1), resolution X / poolCost k ≤ (countAt X j:ℝ)*(ratioRate X)^j := by
  filter_upwards [consecutive k,rate_small,Drift.scale_limit.eventually (eventually_gt_atTop 0)]
    with X g r t
  have q : 0 < k.factorial := Nat.factorial_pos _
  have l : 2 * (resolution X / poolCost k) ≤
      ((countAt X k:ℝ) + countAt X (k+1)) * (ratioRate X)^(k+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right g (pow_nonneg r.1.le _))
    apply le_of_eq
    rw [resolution,poolCost,ratioRate,div_pow,one_pow,mul_pow (2:ℝ) (Drift.scale X),
      pow_succ (Drift.scale X)]
    field_simp
    ring
  by_cases d : resolution X/poolCost k ≤ (countAt X (k+1):ℝ) * (ratioRate X)^(k+1)
  · exact ⟨k+1,mem_Icc.mpr (by omega),d⟩
  refine ⟨k,mem_Icc.mpr (by omega),?_⟩
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r.1.le r.2 (show k ≤ k+1 by omega))
    (Nat.cast_nonneg (α:=ℝ) (countAt X k))
  linarith only [l,d,a]

theorem separation (n K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    ∀ T : ℕ, |((Soft.twins X).card:ℝ) - T| ≤ c*resolution X →
      ∃ H, Fits X n K (ratioRate X^K) H ∧ H 0 = T := by
  have z : ∀ᶠ X : ℕ in atTop, 0 < resolution X := by
    filter_upwards [eventually_gt_atTop 1,Drift.scale_limit.eventually (eventually_gt_atTop 0)]
      with X x p
    exact div_pos (Moving.positive x) p
  apply ambiguity_of_transfer n K
  apply exchange_of_columns (by omega) n (poolCost_pos (K+1+3*n)) z
  have t := (eventually_all_finset (range (n+1))).mpr (fun i _ => rich_pair (K+1+3*i))
  filter_upwards [t,z] with X h x
  intro i w
  obtain ⟨j,y,g⟩ := h i (mem_range.mpr (Nat.lt_succ_of_le w))
  obtain ⟨a,b⟩ := mem_Icc.mp y
  refine ⟨j,mem_Icc.mpr (by omega),le_trans ?_ g⟩
  exact div_le_div_of_nonneg_left x.le (poolCost_pos _) (poolCost_mono (by omega))

theorem certifies (n K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    (∀ H, Fits X n K (ratioRate X^K) H → 0 < H 0) →
    c*resolution X < ((Soft.twins X).card:ℝ) := by
  obtain ⟨c,p,u⟩ := separation n K
  refine ⟨c,p,?_⟩
  filter_upwards [u] with X e
  intro b
  by_contra! l
  obtain ⟨H,f,v⟩ := e 0 (by simpa using l)
  exact (b H f).ne' v

#print axioms rich_pair
#print axioms separation
#print axioms certifies
end
end GapTwo.Chen
