module
public import GapJointScore

@[expose] public section


/-! Isolate one unrestricted square on the translates with two hits.
All weights use the same nonnegative averaging measure. The analytic
input is a signed prime sum, not just a positive mean number of hits. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

structure Trial (H : Finset ℕ) where
  s : Finset ℕ
  ρ : ℕ → ℝ
  y : ℕ → ℝ
  v : ℕ → ℝ
  t : ℕ → ℝ
  w : ℕ → ℝ
  measure : ∀ n ∈ s, 0 ≤ ρ n
  ordinary : ∀ n ∈ s, 0 ≤ w n
  minor : ∀ n ∈ s, t n ≤ w n
  square : ∀ n ∈ s, t n ≤ (y n - v n)^2

def energy (s : Finset ℕ) (ρ y : ℕ → ℝ) := ∑ n ∈ s, ρ n * y n ^ 2

namespace Trial
variable {H : Finset ℕ} (z : Trial H)

def pairs := z.s.filter fun n => 1 < (hits H n).card
def prime := ∑ n ∈ z.s, z.ρ n * (z.t n * (hits H n).card)
def total := ∑ n ∈ z.s, z.ρ n * z.w n
def discarded := energy z.s z.ρ z.v
def pairMass := energy z.pairs z.ρ z.y

theorem residual (two : ∀ n ∈ z.s, (hits H n).card ≤ 2) :
    z.prime - z.total ≤ energy z.pairs z.ρ (fun n => z.y n-z.v n) := by
  unfold prime total energy pairs
  rw [← sum_sub_distrib,sum_filter]
  apply sum_le_sum
  intro n h
  rw [← mul_sub]
  have m := z.minor n h
  have μ := z.measure n h
  have u := two n h
  split
  next high =>
    have eq : (hits H n).card = 2 := by omega
    rw [eq,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by linarith only [m,z.square n h]) μ
  next low =>
    apply mul_nonpos_of_nonneg_of_nonpos μ
    rcases Nat.eq_zero_or_pos (hits H n).card with a|a
    · rw [a,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (z.ordinary n h)
    rw [show (hits H n).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr m

theorem split_cost {A B : ℝ} (b : 0 ≤ B)
    (budget : ∀ y v : ℝ, (y-v)^2 ≤ A*y^2 + B*v^2)
    (two : ∀ n ∈ z.s, (hits H n).card ≤ 2) :
    z.prime - z.total ≤ A*z.pairMass + B*z.discarded := by
  have drop : energy z.pairs z.ρ z.v ≤ z.discarded :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun i h _ => mul_nonneg (z.measure i h) (sq_nonneg _)
  apply le_trans (z.residual two)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left drop b))
  unfold pairMass energy
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have a := mul_le_mul_of_nonneg_left (budget (z.y n) (z.v n))
    (z.measure n (mem_filter.mp hn).1)
  linarith only [a]

theorem price {A B : ℝ} (ha : 1 < A) (hb : 0 ≤ B) (ok : 1 ≤ (A-1)*(B-1))
    (two : ∀ n ∈ z.s, (hits H n).card ≤ 2) :
    z.prime - z.total ≤ A*z.pairMass + B*z.discarded := by
  apply z.split_cost hb _ two
  intro y v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  nlinarith only [sq_nonneg ((A-1)*y+v),mul_le_mul_of_nonneg_right ok (sq_nonneg v)]

#print axioms residual
#print axioms price
end Trial

end
end PrimeWindows.Gap.Bare
