module
public import CitedCounts

@[expose] public section


/-! Subtract only the composites in the population that supplied each
lower bound. Both such remainders concern precisely the same twin count. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Classical
noncomputable section

/-- Counts a genuine product of two primes among the candidate partners. -/
def products (s : Finset ℕ) (x : ℕ) : ℝ := ((s \ twins x).card : ℝ)

def allProducts (x : ℕ) := products (chenSet x) x
def splitProducts (x : ℕ) := products (pool 3 4 x) x

theorem mass {s : Finset ℕ} {x : ℕ} (h : twins x ⊆ s) :
    (s.card:ℝ) = products s x + primeCount x := by
  unfold products primeCount
  exact_mod_cast (card_sdiff_add_card_eq_card h).symm

theorem all_mass (x : ℕ) : chenCount x = allProducts x + primeCount x :=
  mass ((nesting x).1.trans (nesting x).2)

theorem split_mass (x : ℕ) : restricted x = splitProducts x + primeCount x :=
  mass (nesting x).1

theorem transfer {x : ℕ} {a b l r : ℝ}
    (aLow : a ≤ chenCount x) (bLow : b ≤ restricted x)
    (cost : allProducts x ≤ l) (split : splitProducts x ≤ r) :
    max 0 (max (a-l) (b-r)) ≤ primeCount x := by
  rw [all_mass] at aLow
  rw [split_mass] at bLow
  have hn : 0 ≤ primeCount x := Nat.cast_nonneg _
  exact max_le hn (max_le (by linarith) (by linarith))




/-- Bounds for a cumulative count up to y and up to x give a witness
in the difference once they cross. This uses a strict crossing. -/
theorem extract {x y : ℕ} {u v : ℝ} (low : v ≤ primeCount x)
    (high : primeCount y ≤ u) (cross : u < v) :
    ∃ p ∈ twins x, y < p := by
  by_contra! h
  have sub : twins x ⊆ twins y := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,h p hp⟩,b⟩
  have le : primeCount x ≤ primeCount y :=
    Nat.cast_le.mpr (card_le_card sub)
  exact cross.not_ge ((low.trans le).trans high)



end
end PrimeWindows.Benchmark
