module
public import LiftChooseBins

@[expose] public section


/-! Exchange an arbitrary offset of the constant coefficient for real
adjustments of n+1 occupied columns. No assumption on the number of twins. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

structure Transfer (X K n : ℕ) (s : Finset ℕ) (J : ℕ) (w : ℕ → ℝ) (D : ℝ) : Prop where
  size : s.card = n
  top : ∀ j ∈ s, j < J
  occupied : insert J s ⊆ bins X
  high : ∀ j ∈ insert J s, K ≤ j
  population : ∑ j ∈ insert J s, w j = 1
  preserves : ∀ i < n, ∑ j ∈ insert J s, w j * (ratioRate X / 2^i)^j = 1
  funded : ∀ j ∈ insert J s, 0 ≤ (countAt X j:ℝ) + D*w j

theorem exchange_of_columns {K : ℕ} (a : 0 < K) (n : ℕ) {W : ℕ → ℝ} {U : ℝ}
    (z : 0 < U) (y : ∀ᶠ X : ℕ in atTop, 0 < W X)
    (columns : ∀ᶠ X : ℕ in atTop, ∀ i ≤ n, ∃ j ∈ Icc (K+3*i) (K+3*i+2),
      W X/U ≤ (countAt X j:ℝ)*(ratioRate X)^j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, |D| ≤ c*W X →
      ∃ s J w, Transfer X K n s J w D := by
  obtain ⟨C,p,v⟩ := uniform_weights (K+3*n+3)
  refine ⟨1/(U*C),by positivity,?_⟩
  filter_upwards [v,columns,rate_small,y] with X t l r g
  obtain ⟨s,J,e,lo,hi,f,b⟩ := choose_columns K n l
  have q : s ∈ (range (K+3*n+3)).powerset := by
    rw [mem_powerset]
    exact fun j m => mem_range.mpr ((f j m).trans_le (by omega))
  obtain ⟨w,u⟩ := t s q J (mem_range.mpr (by omega)) (by omega) f
  rw [e] at u
  have N : 0 < W X/U := div_pos g z
  intro D h
  refine ⟨s,J,w,e,f,?_,fun j m => (b j m).1,u.1,u.2.1,?_⟩
  · intro j m
    have B := N.trans_le (b j m).2
    apply bin_support
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k,Nat.cast_zero,zero_mul] at B
    exact B.false
  intro j m
  have V : |D| * C ≤ W X/U := by
    apply (mul_le_mul_of_nonneg_right h p.le).trans
    apply le_of_eq
    field_simp
  have M : |D*w j| * ratioRate X ^ j ≤ (countAt X j:ℝ)*ratioRate X ^ j := by
    rw [abs_mul,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (u.2.2 j m) (abs_nonneg _)) (V.trans (b j m).2)
  have d := le_of_mul_le_mul_right M (pow_pos r.1 _)
  linarith only [d,neg_le_abs (D*w j)]

theorem exchange {K : ℕ} (a : 0 < K) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, |D| ≤ c*hurdle X →
      ∃ s J w, Transfer X K n s J w D := by
  have h : 0 < K+3*n := by omega
  refine exchange_of_columns a n (by positivity) ?_ (many_columns a n)
  filter_upwards [eventually_gt_atTop 1,Drift.scale_limit.eventually (eventually_gt_atTop 0)]
    with X x g
  have A := Moving.positive x
  unfold hurdle
  positivity


end
end GapTwo.Lift
