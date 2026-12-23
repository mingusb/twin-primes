import LiftPopulation

/-! The same bound covers every nonnegative integer histogram. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem histogram_formula (s : Finset ℕ) (N : ℕ → ℕ) (m : ℕ) (r : ℝ) :
    (-1:ℝ)^m * extrapolate (reading s N) m r * gain m =
    ∑ j ∈ s, (N j:ℝ) * (residual m j * r^j) := by
  induction m generalizing r with
  | zero => simp [extrapolate,reading,gain,residual]
  | succ m ih =>
    have p : 0 < (2:ℝ)^(m+1) - 1 := (by positivity : 0 < (2:ℝ)^m).trans_le (step m)
    have h : (-1:ℝ)^(m+1) * extrapolate (reading s N) (m+1) r * gain (m+1) =
        (-1:ℝ)^m * extrapolate (reading s N) m r * gain m -
        2^(m+1) * ((-1:ℝ)^m * extrapolate (reading s N) m (r/2) * gain m) := by
      rw [extrapolate,gain,pow_succ (-1:ℝ)]
      field_simp
      ring
    rw [h,ih,ih,Finset.mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [residual,div_pow]
    ring

theorem histogram_bias {s : Finset ℕ} {N : ℕ → ℕ} {P r R : ℝ}
    (m : ℕ) (f : 0 ∈ s) (p : ((∑ j ∈ s, N j:ℕ):ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2) :
    let e := (-1:ℝ)^m * (extrapolate (reading s N) m r - (N 0:ℝ))
    0 ≤ e ∧ e ≤ miss m R * P := by
  have v := zero_lt_one.trans_le (gain_ge m)
  have h : (-1:ℝ)^m * (extrapolate (reading s N) m r - (N 0:ℝ)) * gain m =
      ∑ j ∈ s.erase 0, (N j:ℝ) * (residual m j * r^j) := by
    rw [mul_sub,sub_mul,histogram_formula,←add_sum_erase _ _ f,signs,pow_zero]
    ring
  have d := a.trans b
  have k : residual m (m+1) * R^(m+1) = miss m R * gain m := by
    rw [miss,←lead];field_simp
  dsimp only
  constructor
  · apply nonneg_of_mul_nonneg_left _ v
    rw [h]
    exact sum_nonneg (fun j w => mul_nonneg (by positivity)
      (mul_nonneg (unit m (Nat.pos_of_ne_zero (mem_erase.mp w).1)).1 (pow_nonneg a _)))
  apply le_of_mul_le_mul_right _ v
  rw [h]
  have l : ∑ j ∈ s.erase 0, (N j:ℝ) ≤ P := by
    rw [Nat.cast_sum] at p
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans p
  have u := mul_le_mul_of_nonneg_right l
    (mul_nonneg (unit m (Nat.succ_pos m)).1 (pow_nonneg d (m+1)))
  rw [Finset.sum_mul] at u
  apply le_trans _ (le_trans u (by rw [k];exact le_of_eq (by ring)))
  apply sum_le_sum
  intro j w
  have o := Nat.pos_of_ne_zero (mem_erase.mp w).1
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b _)
    (unit m o).1).trans (largest o d c)) (Nat.cast_nonneg _)

def centre (m : ℕ) (R P y : ℝ) := y - (-1:ℝ)^m * miss m R * P/2

theorem offset {s : Finset ℕ} {N : ℕ → ℕ} {P r R δ : ℝ} {m : ℕ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : ((∑ j ∈ s, N j:ℕ):ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (obs : ∀ i : ℕ, i ≤ m → |g (r/2^i) - reading s N (r/2^i)| ≤ δ) :
    |centre m R P (extrapolate g m r) - (N 0:ℝ)| ≤
      sensitivity m * δ + miss m R * P / 2 := by
  obtain ⟨l,u⟩ := histogram_bias m f p a b c
  obtain ⟨v,w⟩ := abs_le.mp (propagated _ _ _ _ _ obs)
  have y : (-1:ℝ)^m = 1 ∨ (-1:ℝ)^m = -1 := by
    rcases Nat.even_or_odd m with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rw [centre,abs_le]
  rcases y with h|h <;> rw [h] at l u ⊢ <;> constructor <;> linarith only [l,u,v,w]

#print axioms histogram_bias
#print axioms offset
end
end GapTwo.Lift
