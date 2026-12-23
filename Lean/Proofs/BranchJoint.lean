module
public import BranchProgram

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge
open PrimeWindows.TwinBins Calculator.ChenCharge SharpRows SieveDigits Overlap 
open LiveValues PrimeWindows.Regions PrimeWindows.Regions.UnionPrice
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

/-- The centred price test asks for no pointwise covering inequality.
Both terms are evaluated before testing the primality of n. -/
def centred (a : Task) (x : ℕ) (q : ℕ → Sieve) (l : FeePlan x) :=
  a.mean x (fun n => (q n).generate n) +
    max 0 (expression a x q (fun m d => countResidue m d-expected m d) - l.totalAt delta)

def Costs (a : Task) (c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ j : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ (q : ℕ → Sieve) (l : FeePlan x), l.valid ε ∧
      l.cost ≤ x*(log x)^j ∧ centred a x q l ≤ (c+δ)*forecast x

theorem as_price {a : Task} {c : ℝ} (s : Costs a c) : Price a c := by
  intro y hy
  obtain ⟨ε,p,j,w⟩ := s y hy
  refine ⟨ε,p,j,?_⟩
  filter_upwards [w] with x z
  obtain ⟨q,l,v,d,i⟩ := z
  refine ⟨fun n => (q n).generate n,l,fun n _ _ => (q n).clean n,v,d,?_⟩
  rw [boundary,error_eq]
  exact i

theorem both (p : AP)
    (u : Costs (clipped .upper) (priceNew li-GroupPrice.total))
    (v : Costs (clipped .lower) bill21)
    (s : ChenCharge.low marked 10.59552783) :
    (prior → removed → CountLimit 3.185724292952299) ∧
    (Alternative.first → Alternative.extra → CountLimit 3.185136280952299) ∧
    LargePool 1.288402127014254 := joint p (as_price u) (as_price v) s


end
end Calculator.Branch
