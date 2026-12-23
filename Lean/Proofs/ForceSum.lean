module
public import ForceActual

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {β : ℝ}

theorem span_bounds (h : Late x) (hp : p ∈ tested x β) :
    0 ≤ spanAt x p ∧ spanAt x p ≤ β := by
  obtain ⟨_,d,r⟩ := ends_rough hp
  have lp := zero_lt_one.trans_le h.lg
  have s : (1:ℝ)<p := by exact_mod_cast r.one_lt
  have z : (p:ℝ) ≤ (x:ℝ)^β := (Nat.cast_le.mpr d).trans (Nat.floor_le (by positivity))
  have y := Real.log_le_log (zero_lt_one.trans s) z
  rw [Real.log_rpow (Nat.cast_pos.mpr h.pos)] at y
  exact ⟨div_nonneg (Real.log_nonneg s.le) lp.le,(div_le_iff₀ lp).mpr y⟩

theorem prime_weight (h : Late x) (j : 0 < depth β x) :
    (∑ p ∈ tested x β, spanAt x p / p) ≤ 2*β := by
  have y : 0 < log x := zero_lt_one.trans_le h.lg
  have k := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p / (p:ℝ))
    (show tested x β ⊆ (depth β x).primesLE from sdiff_subset)
    (fun p a _ => div_nonneg (Real.log_nonneg (by exact_mod_cast
      (Nat.mem_primesLE.mp a).2.pos)) (by positivity))
  have z := Real.log_le_log (show (0:ℝ) < depth β x from Nat.cast_pos.mpr j)
    (Nat.floor_le (show 0 ≤ (x:ℝ)^β by positivity))
  rw [Real.log_rpow (Nat.cast_pos.mpr h.pos)] at z
  unfold spanAt
  simp_rw [div_right_comm _ (log x) _]
  rw [← sum_div,div_le_iff₀ y]
  linarith only [k.trans (logweight j),z]

theorem sum_fees (h : Late x) (j : 0 < depth β x) (b : 0 < β) :
    (∑ p ∈ tested x β, surcharge x p ^ 2 / p) ≤
      2*(2*β^2+(cutoff x:ℝ)⁻¹) := by
  have m (p : ℕ) (hp : p ∈ tested x β) :
      surcharge x p ^ 2 / p ≤ 2*(β*(spanAt x p / p)+remnant p) := by
    have z := span_bounds h hp
    have a := (mul_le_mul_of_nonneg_left z.2 z.1)
    have u : surcharge x p ^ 2 ≤ 2*(β*spanAt x p + (Bare.r p)^2) := by
      rw [surcharge,one_div]
      change (spanAt x p+Bare.r p)^2 ≤ _
      nlinarith only [a,sq_nonneg (spanAt x p-Bare.r p)]
    exact (div_le_div_of_nonneg_right u (Nat.cast_nonneg _)).trans_eq (by unfold remnant;ring)
  have g := sum_le_sum m
  simp only [← mul_sum,sum_add_distrib] at g
  have a := mul_le_mul_of_nonneg_left (prime_weight h j) b.le
  have r := remainder_sum h.low (P:=tested x β) (fun _ i => (ends_rough i).1)
  linarith only [g,a,r]

theorem sum_mesh (h : Late x) (b : β ≤ 1) :
    (∑ p ∈ tested x β, surcharge x p ^ 2) ≤ (depth β x:ℝ)*4 := by
  have m (p : ℕ) (hp : p ∈ tested x β) : surcharge x p ^ 2 ≤ 4 := by
    have pp : (2:ℝ)≤p := by exact_mod_cast (ends_rough hp).2.2.two_le
    have u : (1:ℝ) ≤ p-1 := by linarith
    have a := span_bounds h hp
    have z : 1/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr u
    have v := one_div_nonneg.mpr (show 0 ≤ (p:ℝ)-1 by linarith)
    have e : 0 ≤ surcharge x p := add_nonneg a.1 v
    have d : surcharge x p ≤ 2 := by unfold surcharge;linarith only [a.2,b,z]
    nlinarith only [d,e]
  have s := sum_le_sum m
  rw [sum_const,nsmul_eq_mul] at s
  have z : tested x β ⊆ Icc 1 (depth β x) :=
    fun _ i => mem_Icc.mpr ⟨(ends_rough i).2.2.pos,(ends_rough i).2.1⟩
  have q : (tested x β).card ≤ depth β x := by simpa using card_le_card z
  exact s.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (by norm_num))
#print axioms sum_fees

end
end PrimeWindows.Gap.Frequency
