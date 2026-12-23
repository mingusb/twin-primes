import LiftCentre

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem population_limit {X k : ℕ} (a : 2^k ≤ X) (b : 0 < k) :
    (primes X).card ≤ 2*X/k := by
  rw [Nat.le_div_iff_mul_le b,mul_comm]
  exact population a

theorem trillion_population : (primes (10^12)).card ≤ 51282051282 :=
  (population_limit (by norm_num : (2:ℕ)^39 ≤ 10^12) (by norm_num)).trans (by norm_num)

theorem seven_budget :
    sensitivity 6 * (1/20) + miss 6 (1/6) * 51282051282 / 2 < 0.444 := by
  norm_num [sensitivity,miss,tri]

theorem seven {s : Finset ℕ} {N : ℕ → ℕ} {r : ℝ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : (∑ j ∈ s, N j) ≤ 51282051282)
    (a : 0 ≤ r) (b : r ≤ 1/6)
    (obs : ∀ i : ℕ, i < 7 → |g (r/2^i) - reading s N (r/2^i)| ≤ 1/20) :
    |centre 6 (1/6) 51282051282 (extrapolate g 6 r) - (N 0:ℝ)| < 0.444 := by
  exact lt_of_le_of_lt (offset (N:=N) f (by exact_mod_cast p) a b (by norm_num)
    (fun i h => obs i (by omega))) seven_budget

theorem seven_actual {g : ℝ → ℝ} (e : accurate (10^12) 6 (ratioRate (10^12)) (1/20) g) :
    |centre 6 (1/6) 51282051282 (extrapolate g 6 (ratioRate (10^12))) -
      ((Soft.twins (10^12)).card:ℝ)| < 0.444 := by
  rw [←bin_zero]
  apply seven (s:=bins (10^12)) (mem_insert_self _ _) (by rw [bin_count];exact trillion_population)
    (le_trans (by norm_num) trillion_rate.1) trillion_rate.2
  intro i h
  rw [bin_reading]
  exact e i (by omega)

#print axioms trillion_population
#print axioms seven
#print axioms seven_actual
end
end GapTwo.Lift
