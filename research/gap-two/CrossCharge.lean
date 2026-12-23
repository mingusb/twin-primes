import MultiExample

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem residual_drop (d X : ℕ) (tag : ℕ → ℕ) (r : ℝ) :
    r * dropAt (sample X tag) (2*d+1) r =
      ∑ q ∈ primes X, charge (2*d+1) r (tag q+1) := by
  have h := Paired.deduction d X tag r
  rw [Paired.adjust _ (by omega),←all_columns] at h
  unfold omitted at h
  linarith only [h]

theorem lead_drop (d X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (p : 0 ≤ r) :
    (bin X tag (2*d+1):ℝ)*charge (2*d+1) r (2*d+1+1) ≤
    r * dropAt (sample X tag) (2*d+1) r := by
  rw [residual_drop]
  have h := Paired.restrict (W:={2*d+1}) X tag (g:=fun j => charge (2*d+1) r (j+1))
      (fun j => (charge_bounds p (2*d+1) (Nat.succ_pos j)).1)
  rwa [sum_singleton,mul_comm] at h

theorem rescale {a b L : ℝ} (q : 0 < b) (m : ℕ) :
    charge m (a/L) (m+1) = (a/b)^(m+1)*charge m (b/L) (m+1) := by
  rw [charge,charge,show a/L=a/b*(b/L) by rw [←mul_div_assoc,div_mul_cancel₀ _ q.ne'],
    mul_pow]
  ring

def transfer (m : ℕ) (a b v : ℝ) := (a/b)^m*v

theorem trans_cost {a b v : ℝ} (q : 0 < b) (n X : ℕ) :
    (a/b)^(n+1)*(b/Drift.scale X*(v*forecast X)) =
      a*transfer n a b v * resolution X := by
  rw [transfer,resolution,pow_succ]
  generalize (a/b)^n = z
  conv_lhs => rw [show z * (a/b) = z*a / b by ring, show b / Drift.scale X * (v*forecast X) =
    b * (v*forecast X/Drift.scale X) by ring,←mul_assoc,div_mul_cancel₀ _ q.ne']
  ring

theorem transferred {a b v : ℝ} (p : 0 < a) (q : 0 < b) (d X : ℕ) (tag : ℕ → ℕ)
    (l : 0 < Drift.scale X)
    (e : dropAt (sample X tag) (2*d+1) (b/Drift.scale X) ≤ v * forecast X) :
    a/Drift.scale X * dropAt (sample X tag) (2*d+1) (a/Drift.scale X) ≤
      a * transfer (2*d+1) a b v * resolution X +
      2 * (a/Drift.scale X) * omitted X tag (2*d+1) (a/Drift.scale X) := by
  refine (drop_bill d X tag (by positivity)).trans (add_le_add_left ?_ _)
  rw [rescale q, mul_left_comm, ←trans_cost q]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (lead_drop d X tag (by positivity)).trans (mul_le_mul_of_nonneg_left e (by positivity))

#print axioms residual_drop
#print axioms lead_drop
#print axioms rescale
#print axioms trans_cost
#print axioms transferred
end
end GapTwo.Cross
