module
public import MirrorCancel

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def coeff (D k d : ℕ) : ℝ :=
  if k*d ≤ D then (moebius d : ℝ) * (log D - log k - log d) else 0

def model (D X : ℕ) := ∑ k ∈ odds D, wt k *
    ∑ d ∈ odds D, coeff D k d * mean X d

/-- The small-modulus main term has no asymptotic correction, even if D
is a function of the interval. -/
theorem main {D : ℕ} (h : 1 ≤ D) (X : ℕ) :
    model D X = log D * (primes X).card := by
  have u := cancel h (fun i => (log D - log i) * (primes X).card)
  rw [Nat.cast_one,log_one,sub_zero,box,sum_filter,sum_product,sum_comm] at u
  refine (Eq.trans ?_ u)
  unfold model
  apply sum_congr rfl
  intro k i
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro d j
  have x := (odds_iff.mp i).1
  have y := (odds_iff.mp j).1
  change wt k * (coeff D k d * mean X d) = if d*k ≤ D then
    (moebius d : ℝ) * wt (d*k) * ((log D - log ((d*k:ℕ):ℝ)) * _) else 0
  rw [coeff,mul_comm k d]
  split
  · rw [mean,mul y x,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linear_combination
      wt k * (log D - log k - log d) * (primes X).card * inverse d
  · rw [zero_mul,mul_zero]

theorem coeff_bound {D k d : ℕ} (u : 1 ≤ k) (v : 1 ≤ d) (h : 1 ≤ D) :
    |coeff D k d| ≤ log D := by
  have a := log_nonneg (Nat.one_le_cast.mpr h : (1:ℝ) ≤ D)
  rw [coeff]
  split
  next b =>
    have j := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos u v)) (Nat.cast_le.mpr b)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at j
    have i := log_nonneg (Nat.one_le_cast.mpr u : (1:ℝ) ≤ k)
    have l := log_nonneg (Nat.one_le_cast.mpr v : (1:ℝ) ≤ d)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ log D - log k - log d by linarith)]
    have c : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    exact (mul_le_of_le_one_left (by linarith) c).trans (by linarith)
  · simpa using a


#print axioms coeff_bound
end
end GapTwo.Mirror
