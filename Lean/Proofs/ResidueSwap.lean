module
public import ResidueBins

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

/-- An ordinary cover of seven equal rows. Count pairs, not distinct sums.
Every row gets at least N representations, hence any row gets at most
the total minus 6N. -/
theorem height {A D : Finset ℕ} {N : ℕ} (u : ∀ r, N ≤ ways A D r) (r : Z) :
    6*N + ways A D r ≤ A.card * D.card := by
  have q := sum_le_sum (s:=univ.erase r) (f:=fun _ => N)
    (g:=ways A D) (fun i _ => u i)
  have k : (univ.erase r).card = 6 := by
    rw [card_erase_of_mem (mem_univ r),card_univ,ZMod.card]
  rw [sum_const,k,smul_eq_mul] at q
  rw [← counts,← sum_erase_add _ _ (mem_univ r)]
  exact Nat.add_le_add_right q _





end
end PrimeWindows.Gap.Extract.Modular
