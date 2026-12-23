module
public import MirrorError

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def jackpot (X : ℕ) := ∑ p ∈ Soft.twins X, log ((p+2:ℕ):ℝ)
def extras (X : ℕ) := ∑ p ∈ primes X with ¬(p+2).Prime, vonMangoldt (p+2)

theorem separated (X : ℕ) : capital X = jackpot X + extras X := by
  rw [capital,←sum_filter_add_sum_filter_not (primes X) (fun p => (p+2).Prime)]
  exact congrArg (· + extras X) (sum_congr (by rfl) (fun p m =>
    vonMangoldt_apply_prime (mem_filter.mp m).2))

theorem extras_pos (X : ℕ) : 0 ≤ extras X :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem powers (X : ℕ) :
    extras X ≤ Chebyshev.psi (2*X+2) - Chebyshev.theta (2*X+2) := by
  let s := (primes X).filter fun p => ¬(p+2).Prime
  have b : s.image (·+2) ⊆ (Ioc 0 ⌊(2*(X:ℝ)+2)⌋₊).filter fun n => ¬n.Prime := by
    intro n m
    obtain ⟨p,i,rfl⟩ := mem_image.mp m
    obtain ⟨r,t⟩ := mem_filter.mp i
    have z := (mem_Ioc.mp (mem_filter.mp r).1).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(Nat.le_floor (by exact_mod_cast
      (by omega : p+2 ≤ 2*X+2)))⟩,t⟩
  have d := sum_le_sum_of_subset_of_nonneg b (f := fun n => vonMangoldt n)
    (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_image (fun _ _ _ _ a => Nat.add_right_cancel a)] at d
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact d

theorem compare {X : ℕ} (x : 2 ≤ X) :
    log X * (Soft.twins X).card ≤ jackpot X ∧
    jackpot X ≤ (log X + log 3) * (Soft.twins X).card := by
  have v (p : ℕ) (m : p ∈ Soft.twins X) :
      log X ≤ log ((p+2:ℕ):ℝ) ∧ log ((p+2:ℕ):ℝ) ≤ log X + log 3 := by
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp m).1).1
    have t : 0 < X := by omega
    rw [←log_mul (by positivity : (X:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    exact ⟨log_le_log (by positivity) (by exact_mod_cast (by omega : X ≤ p+2)),
       log_le_log (by positivity) (by exact_mod_cast (by omega : p+2 ≤ X*3))⟩
  unfold jackpot
  constructor
  · simpa [mul_comm,add_mul,mul_add] using sum_le_sum (s := Soft.twins X) (fun p m => (v p m).1)
  · simpa [mul_comm,add_mul,mul_add] using sum_le_sum (s := Soft.twins X) (fun p m => (v p m).2)

#print axioms separated

#print axioms compare
end
end GapTwo.Mirror
