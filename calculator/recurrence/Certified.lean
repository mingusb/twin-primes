import Sieve50
import PairBudget
import Submission.Solution

/-! No prime-distribution hypothesis in the public statements below.
The last theorem spells out the counted set without project definitions. -/
namespace PrimeWindows.Gap
open Finset Extract Classical

theorem positive50 : Excess 50 :=
  fromBV BombieriVinogradov.bombieriVinogradov

theorem hits50 : Counts.MeetsAll 50 After :=
  positive50.dyadic.tagged.meets

theorem all_lengths (L : ℕ) :
    L/290 ≤ Tally After 0 L ∧ L/145 ≤ Tally (fun d => After (2*d)) 0 L ∧
    L/97 ≤ Tally (fun d => After (6*d)) 0 L :=
  (Counts.all_counts hits50).1 L

theorem three_classes {N L : ℕ} (h : 6*N ≤ L+2) :
    2403*N ≤ 115345 * (Tally After 0 L + 1) :=
  Modular.Triad.all_cutoffs hits50 h

theorem paired_floor (L : ℕ) : (500*L-376000)/142529 ≤ Tally After 0 L :=
  Modular.Triad.all_paired hits50 L

theorem after_million : 3509 ≤ Tally After 0 1000000 :=
  Modular.Triad.net_million hits50 le_rfl

/-- Count sizes, not occurrences. Each size must work for *every* prescribed
lower bound on the length of the immediately preceding prime gap. -/
theorem explicit_million :
    3509 ≤ ((Ioc 0 1000000).filter (fun d : ℕ => ∀ M : ℕ, ∃ a p q : ℕ,
      (a.Prime ∧ p.Prime ∧ a < p ∧ ∀ r, a < r → r < p → ¬Nat.Prime r) ∧
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬Nat.Prime r) ∧
      M < p-a ∧ q-p = d)).card := after_million

#print axioms BombieriVinogradov.bombieriVinogradov
#print axioms positive50
#print axioms hits50
#print axioms all_lengths
#print axioms three_classes
#print axioms paired_floor
#print axioms after_million
#print axioms explicit_million
end PrimeWindows.Gap
