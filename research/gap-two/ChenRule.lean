import ChenStrict

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

/-- The endpoint in the hypothesis is included because the
lower bound on the omitted contributions is strict. -/
theorem bound {b t : ℝ} (p : 0 ≤ t) (d : ℕ) (h : b < 0.34325 * full (2*d+1) t) :
    ∀ᶠ X : ℕ in atTop,
    estimate (2*d+1) (t/Drift.scale X) X + b * resolution X < (Soft.twins X).card := by
  filter_upwards [all_charges p h] with X a
  rwa [← Lift.difference,lt_sub_iff_add_lt'] at a

theorem applies {b t : ℝ} (p : 0 ≤ t) (d : ℕ) (h : b < 0.34325 * full (2*d+1) t)
    (e : arbitrarily (fun X => -estimate (2*d+1) (t/Drift.scale X) X ≤ b * resolution X)) :
    Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp (bound p d h)
  intro N
  obtain ⟨X,x,q⟩ := e (m+N)
  have u := f X (by omega)
  have v : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp (by linarith only [u,q])
  obtain ⟨w,s⟩ := card_pos.mp v
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨w,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

theorem trial (d n : ℕ) (t b : ℝ) (a : 0 < t)
    (h : b ≤ 0.34325 * account (2*d+1) t n)
    (e : arbitrarily (fun X => -estimate (2*d+1) (t/Drift.scale X) X ≤ b * resolution X)) :
    Shared.Goal :=
  applies a.le d (h.trans_lt (mul_lt_mul_of_pos_left (below_full a _ _) (by norm_num))) e

theorem two_sum {b t : ℝ} (a : 0 ≤ t)
    (h : b < 0.34325 * (t * (exp t - exp (t/2) - t/2))) :
    ∀ᶠ X : ℕ in atTop,
    2 * Soft.mass (t/Drift.scale X/2) X - Soft.mass (t/Drift.scale X) X +
      b * resolution X < (Soft.twins X).card := by
  rw [←first_full] at h
  filter_upwards [bound a 0 h] with X k
  norm_num [Lift.estimate,extrapolate] at k
  linarith only [k]

theorem threshold : 0.019684675944 < 0.34325 * full 1 (1/2) :=
  first_ten.trans (mul_lt_mul_of_pos_left (below_full (by norm_num) _ _) (by norm_num))

theorem rule (e : arbitrarily (fun X => Soft.mass (ratioRate X) X -
    2 * Soft.mass (ratioRate X/2) X ≤ 0.019684675944 * resolution X)) : Shared.Goal := by
  apply applies (by norm_num) 0 threshold
  intro N
  obtain ⟨X,x,p⟩ := e N
  refine ⟨X,x,?_⟩
  rw [ratioRate,←div_div] at p
  norm_num [Lift.estimate,extrapolate]
  linarith only [p]

#print axioms bound
#print axioms applies
#print axioms trial
#print axioms two_sum
#print axioms threshold
#print axioms rule
end
end GapTwo.Chen
