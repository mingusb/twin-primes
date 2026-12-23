module
public import UnitSignal

@[expose] public section


/-! The sharp information available from the surviving count H, the
three-factor count D and an extra semiprime upper bound. The converse
below concerns abstract count triples, not the realization of primes. -/
namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section

def B (X : ℕ) :=
  ((primes X).filter (fun p => clean X (p+2) ∧ cardFactors (p+2) = 2)).card

theorem exact_partition (X : ℕ) : T X + B X + D X = H X := by
  have l (p : ℕ) (v : p ∈ primes X) :
      (if (p+2).Prime then 1 else 0) +
      (if clean X (p+2) ∧ cardFactors (p+2) = 2 then 1 else 0) +
      (if triple X p then 1 else 0) =
      (if passes X p then (1:ℕ) else 0) := by
    obtain ⟨e,h⟩ := inside.mp (mem_filter.mp v).1
    by_cases a : (p+2).Prime
    · simp [a,includes e a,triple,cardFactors_apply_prime a]
    by_cases b : passes X p
    · have u := ShiftParity.countLimit (k:=4) (n:=p+2) (by omega)
        ((by omega : p+2 ≤ 2*X+2).trans_lt b)
      have i := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
      have d : cardFactors (p+2) ≠ 1 := fun w => a (cardFactors_eq_one_iff_prime.mp w)
      rcases (by omega : cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3) with w|w <;>
        simp [a,atShift,b,triple,w]
    simp [a,b,atShift,triple]
  have twins : (primes X).filter (fun p => (p+2).Prime) = (band X).filter Twins := by
    ext p
    simp [primes,Twins,and_assoc]
  have s := sum_congr (s₁:=primes X) rfl l
  simp only [sum_add_distrib,sum_boole,twins,Nat.cast_id] at s
  exact s

theorem sharp (X : ℕ) : 0 < signal X 1 ↔ B X + 2 * D X < H X := by
  rw [unit_signal,sub_pos,Nat.cast_lt]
  have := exact_partition X
  omega

/-- Exact criterion for forcing a positive unit score by count bounds alone. -/
theorem count_test (h d cap : ℕ) (e : d ≤ h) :
    (∀ t b : ℕ, t + b + d = h → b ≤ cap → d < t) ↔ cap + 2*d < h := by
  constructor
  · intro all
    specialize all (h-d-min cap (h-d)) (min cap (h-d)) (by omega) (min_le_left _ _)
    omega
  omega

/-- Keeping the actual H and D at every scale permits a formal allocation
with zero one-factor terms. This only tests the sufficiency of the totals. -/
theorem counts_alone :
    ∃ b : ℕ → ℕ, ∀ X, 0 + b X + D X = H X ∧ ¬ D X < 0 := by
  exact ⟨fun X => T X + B X, fun X => ⟨by simpa using exact_partition X, Nat.not_lt_zero _⟩⟩

#print axioms exact_partition
#print axioms sharp
#print axioms count_test
#print axioms counts_alone
end
end ShiftTest
