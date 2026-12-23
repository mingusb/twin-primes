module
public import PairQuota

@[expose] public section


/-! Discrete partial summation, over the integers. u counts objects,
v charges each object at least t³ on entry beyond cut t. A linear
upper bound on v therefore controls the whole, including the tail. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section

theorem sum_cubes {u v : ℕ → ℕ} {D K : ℕ} (d : 0 < D)
    (start : D^3 * u D ≤ v D)
    (step : ∀ t, D ≤ t → t^3 * u (t+1) + v t ≤ t^3 * u t + v (t+1))
    (price : ∀ t, D ≤ t → v t ≤ K*t) (T : ℕ) (h : D ≤ T) :
    2*D^3 * u T ≤ K*(3*D+2) := by
  have paid (t : ℕ) (ht : D ≤ t) :
      2*D^3*t^3 * u t + (3*t+2)*D^3*K ≤
      2*D^3*v t + (3*D+2)*t^3*K := by
    induction t, ht using Nat.le_induction with
    | base => nlinarith only [Nat.mul_le_mul_left (2*D^3) start]
    | succ t ht ih =>
      have p : 0 < t := d.trans_le ht
      have a := Nat.mul_le_mul_left (2*D^3) (step t ht)
      have b := Nat.mul_le_mul_left (2*D^3*(3*t^2+3*t+1)) (price (t+1) (by omega))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < t^3 by positivity)
      have k : 0 ≤ D^3*K*t*(3*t+1) := Nat.zero_le _
      nlinarith only [Nat.mul_le_mul_left ((t+1)^3) a, Nat.mul_le_mul_left ((t+1)^3) ih, b, k]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T^3 by have : 0 < T := d.trans_le h; positivity)
  nlinarith only [paid T h,Nat.mul_le_mul_left (2*D^3) (price T h),
    Nat.zero_le (D^3*K*(T+2))]

#print axioms sum_cubes

end
end PrimeWindows.Benchmark.Rectangle
