import MarkTransfer

/-! The error term in Wu's formulation sums only over divisors of
a squarefree primorial. A restriction of a convolution to this set
requires a cross-coprimality correction. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section
open Finset Classical
open scoped ArithmeticFunction.zeta

theorem restricted_pair {a b P : ℕ} (s : Squarefree P) :
    a*b ∣ P ↔ a ∣ P ∧ b ∣ P ∧ a.Coprime b := by
  refine ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h,
    Nat.coprime_of_squarefree_mul (s.squarefree_of_dvd h)⟩,?_⟩
  rintro ⟨l,r,c⟩
  exact c.mul_dvd_of_dvd_of_dvd l r

theorem insert_mask {a b P : ℕ} (s : Squarefree P) :
    (if a*b ∣ P then (1:ℝ) else 0) =
      if a ∣ P ∧ b ∣ P then
        ∑ d ∈ (Nat.gcd a b).divisors, (ArithmeticFunction.moebius : FixedShift.AF) d
      else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply
    (f:=(ArithmeticFunction.moebius : FixedShift.AF)) (x:=Nat.gcd a b)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  simp only [← h,restricted_pair s,Nat.coprime_iff_gcd_eq_one]
  split_ifs <;> aesop

theorem long_mask {a b d g : ℕ} (h : g ∈ (Nat.gcd a b).divisors) :
    g^2 ∣ d*(a*b) := by
  have v := Nat.dvd_of_mem_divisors h
  rw [sq]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (v.trans (Nat.gcd_dvd_left a b))
    (v.trans (Nat.gcd_dvd_right a b))) d

/-- The old and the new intervals do not reuse the twofold correction
from Ibarra (7.3). -/
theorem disjoint_credit {t : ℝ} (h : 2/7 ≤ t) (p : t ≤ 3/10) :
    3 ≤ 12*(11/20-t) ∧ 3 ≤ 12*(1-5*t/2) ∧
    12*(1-5*t/2) ≤ 24/7 ∧ t < 37/120 := by
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Even before taking limits, the mark interval can be partitioned
using integer comparisons. It has no overlap at either endpoint. -/
theorem row_partition (x d : ℕ) :
    (x^2 ≤ d^7 ∧ d^3 < x) ↔
    (x^2 ≤ d^7 ∧ d^10 < x^3 ∧ d^3 < x) ∨
    (x^2 ≤ d^7 ∧ x^3 ≤ d^10 ∧ d^3 < x) := by omega

#print axioms insert_mask
#print axioms long_mask

end
end PrimeWindows.Benchmark.Marked
