module
public import SwitchOrders

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge

def countTest (x : ℕ) (a : Demand) (f : ℕ → ℝ) :=
  match a with
  | .moved => ∑ n ∈ Icc 1 x, (TwinBins.repair (weight (trial x).next (n+2)):ℝ) * f n
  | .row w _ => ∑ p ∈ pre w x, f (plus p-2)

def primeTest (n : ℕ) : ℝ := if n.Prime then 1 else 0

def actual (x : ℕ) (a : Demand) :=
  match a with
  | .moved => payment (trial x).next x
  | .row w _ => hits w x

theorem evaluated (x : ℕ) (a : Demand) : actual x a = countTest x a primeTest := by
  cases a with
  | moved =>
    simp only [actual,payment,TwinBins.starts,countTest,primeTest,sum_filter,mul_ite,mul_one,mul_zero]
  | row w _ => exact before_test w x

theorem respect {f g : ℕ → ℝ} (x : ℕ) (a : Demand) (h : ∀ n, f n ≤ g n) :
    countTest x a f ≤ countTest x a g := by
  cases a with
  | moved => exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg _)
  | row w _ => exact sum_le_sum fun p _ => h _

/-- A primality-free majorant for the shifted input. It uses only
divisibility by odd integers up to b. The early part pays every n≤b. -/
def filterAt (b n : ℕ) : ℝ :=
  if n ≤ b ∨ (∀ d : ℕ, 2 ≤ d → d ≤ b → Odd d → ¬d ∣ n) then 1 else 0

theorem sieve_le (b n : ℕ) : primeTest n ≤ filterAt b n := by
  unfold primeTest filterAt
  split
  · rename_i h
    split
    · exact le_rfl
    rename_i i
    exfalso
    apply i
    by_cases f : n ≤ b
    · exact Or.inl f
    · right
      intro d lo hi _ e
      have m := (Nat.prime_def_lt.mp h).2 d (by omega) e
      omega
  · split <;> norm_num

theorem majorant (x : ℕ) (a : Demand) (b : ℕ) :
    actual x a ≤ countTest x a (filterAt b) := by
  rw [evaluated]
  exact respect _ _ (sieve_le b)

#print axioms evaluated
#print axioms majorant

end
end Calculator.Switching
