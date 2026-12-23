module
public import ChenRows

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-! The log cutoffs in the paper have exact, decidable tests. -/
variable {x p : ℕ}

theorem below {q a b : ℕ} (hx : 1 < x) (hq : 0 < q) (hb : 0 < b) :
    size x q < (a:ℝ)/b ↔ q^b < x^a := by
  have X : (1:ℝ) < x := by exact_mod_cast hx
  have Q : (0:ℝ) < q := by exact_mod_cast hq
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have T : 0 < (x:ℝ) := by linarith
  have t : q^b < x^a ↔ log ((q:ℝ)^b) < log ((x:ℝ)^a) := by
    rw [log_lt_log_iff (by positivity) (by positivity)]; norm_cast
  rw [t,log_pow,log_pow,size,div_lt_div_iff₀ (log_pos X) B,mul_comm (log (q:ℝ))]

theorem exact_small (h : 1 < x) : smalls x p =
    (fac p).filter fun r => r^36 < x^5 := by
  ext q
  rw [smalls,mem_filter,mem_filter,and_congr_right_iff]
  intro t
  simpa using (below (a:=5) (b:=36) h (Nat.prime_of_mem_primeFactors t).pos (by decide))

theorem exact_mid (h : 1 < x) : middle x p =
    (fac p).filter fun r => x^5 ≤ r^36 ∧ r^7 < x^2 := by
  ext q
  rw [middle,band,mem_filter,mem_filter,and_congr_right_iff]
  intro t
  have m := (Nat.prime_of_mem_primeFactors t).pos
  have a := below (a:=5) (b:=36) h m (by decide)
  have b := below (a:=2) (b:=7) h m (by decide)
  norm_num at a b
  rw [← not_lt,a,b,not_lt]

theorem exact_count (h : 1 < x) {q : ℕ} (v : 0 < q) :
    eligible x p q = ((smalls x p).filter fun r => (r*q)^42 < x^17).card := by
  unfold eligible
  congr 1
  ext r
  rw [mem_filter,mem_filter,and_congr_right_iff]
  intro t
  have m := (Nat.prime_of_mem_primeFactors (mem_filter.mp t).1).pos
  have a := below (a:=17) (b:=42) h (Nat.mul_pos m v) (by decide)
  rw [size,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div] at a
  norm_num at a
  exact a
#print axioms exact_count

end
end Calculator.ChenCharge
