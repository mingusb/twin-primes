module
public import FactSieveWindow

@[expose] public section


/-! An obstruction for the particular aggregated bound. Its allowance
also covers every member of the pool, including all twins. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section





def poolSize (X y : ℕ) := (eligiblePool X (removeSmall y)).card






theorem pool_balance {X y : ℕ} (le : y ≤ X+2) :
    poolSize X y = T X + (composites X y).card := by
  have eq : (eligiblePool X (removeSmall y)).filter (fun p => (p+2).Prime) = truePairs X := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,t⟩ := mem_filter.mp hp
      obtain ⟨m,pr⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1
      exact mem_filter.mpr ⟨m,pr,t⟩
    intro hp
    obtain ⟨m,pr,t⟩ := mem_filter.mp hp
    have e : atMostTwo (p+2) := by
      rw [atMostTwo,ArithmeticFunction.cardFactors_apply_prime t]; decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,pr⟩,e⟩,
      safe_cut le p m t⟩,t⟩
  have count := card_filter_add_card_filter_not (s:=eligiblePool X (removeSmall y))
    (fun p => (p+2).Prime)
  rw [eq] at count
  exact count.symm

#print axioms pool_balance

end
end ShiftTest.Facts.Sieve
