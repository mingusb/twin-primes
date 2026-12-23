import LiftScale

/-! The quantities displayed by the worksheet. There is no numerical
cutoff on the analytic statement; the explicit bound holds from X = 16. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

theorem half_rate {X : ℕ} (h : 16 ≤ X) : 0 < ratioRate X ∧ ratioRate X ≤ 1/2 := by
  have a : exp 1 < log (16:ℝ) := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9,Real.exp_one_lt_d9]
  have l : exp 1 < log (X:ℝ) := a.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h))
  have t : 1 < Drift.scale X :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans l)).mpr l
  have p : 0 < Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr (by positivity), by unfold ratioRate; field_simp;linarith⟩

def price (m : ℕ) := (15.23:ℝ)/denom m

theorem targets : price 3 < 0.046 ∧ price 5 < 0.000025 ∧
    price 7 < 0.000000001 ∧ price 9 < 0.000000000000002 := by
  norm_num [price,denom,gain]

theorem from_share (d : ℕ)
    (g : ∀ N : ℕ, ∃ X ≥ N, price (2*d+1)*Sharp.size X < ((Soft.twins X).card:ℝ)) :
    arbitrarily (fun X => 0 < estimate (2*d+1) (ratioRate X) X) := by
  obtain ⟨n,t⟩ := eventually_atTop.mp scale_bound
  intro N
  obtain ⟨X,x,a⟩ := g (n+N)
  rw [price,div_mul_eq_mul_div] at a
  exact ⟨X,by omega,by linarith only [a,t X (by omega) d]⟩

theorem lower_sign (d : ℕ) (g : arbitrarily
    (fun X => 0 < estimate (2*d+1) (ratioRate X) X)) : Shared.Goal := by
  obtain ⟨n,t⟩ := eventually_atTop.mp rate_small
  intro N
  obtain ⟨X,x,a⟩ := g (n+N)
  obtain ⟨b,c⟩ := t X (by omega)
  have h : 0 < (Soft.twins X).card :=
    (Nat.cast_pos (α:=ℝ)).mp (a.trans_le (sub_nonneg.mp (faithful b.le c).1))
  obtain ⟨p,u⟩ := card_pos.mp h
  obtain ⟨i,j⟩ := mem_filter.mp u
  obtain ⟨m,z⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp m).1,z,j⟩

#print axioms half_rate
#print axioms targets
#print axioms lower_sign
end
end GapTwo.Lift
