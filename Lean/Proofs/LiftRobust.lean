module
public import LiftFrontier

@[expose] public section


/-! Even without knowing the number of primes in the interval, the
shorter sign test recovers the exact count with noisy input. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

theorem prime_cap {X : ℕ} (x : 2 ≤ X) : (primes X).card ≤ X / 2 := by
  have h {p : ℕ} (u : p ∈ primes X) : X < p ∧ p ≤ 2*X ∧ ∃ k, p = 2*k+1 := by
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    exact ⟨l,r,b.odd_of_ne_two (by omega)⟩
  refine (card_le_card_of_injOn (t := range (X/2)) (fun p : ℕ => X - (p+1)/2) ?_ ?_).trans (le_of_eq (card_range _))
  · intro p hp
    obtain ⟨l,r,k,v⟩ := h hp
    apply mem_range.mpr
    dsimp
    omega
  intro p hp q hq eq
  obtain ⟨l,r,k,v⟩ := h hp
  obtain ⟨i,j,w,z⟩ := h hq
  dsimp at eq
  omega

theorem rate_256 {X : ℕ} (x : 256 ≤ X) : ratioRate X ≤ 3/10 := by
  have u : exp (5/3) < log (256:ℝ) := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
    push_cast
    have s : exp (5/3) ^ 3 = exp 1 ^ 5 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; norm_num
    have v : exp (5/3) ^ 3 < (8 * log 2)^3 := by
      rw [s]
      exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 5).trans_lt
        ((by norm_num : (2.7182818286:ℝ)^5 < (8 * 0.6931471803)^3).trans_le
          (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.log_two_gt_d9]) 3))
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) v
  have l := u.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast x : (256:ℝ) ≤ X))
  have y : 5/3 < Drift.scale X := (Real.lt_log_iff_exp_lt ((exp_pos _).trans l)).mpr l
  have p : 0 < Drift.scale X := by linarith
  unfold ratioRate
  field_simp
  linarith

theorem absolute_bias {X d : ℕ} {r : ℝ} (x : 2 ≤ X) (a : 0 ≤ r) (h : r ≤ 1/2) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤ miss (2*d+1) r * (X/2:ℝ) := by
  have v : ((primes X).card:ℝ) ≤ X/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mp (prime_cap x)
  exact (charge_starts a h d X).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Nat.cast_nonneg _)).trans v) (by unfold miss;positivity))

#print axioms prime_cap
#print axioms rate_256
#print axioms absolute_bias
end
end GapTwo.Lift
