import FullProfile

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

/-- Check that each component is literally the base-x logarithm
of the squarefree integer assigned to that coordinate. -/
theorem coordinate (h : Late x) (a : i ∈ (roots H x).labels) (s : ↥H) :
    sizeAt x (word H x i) s = log ((roots H x).atMark i s) / log x := by
  let P := ((roots H x).atMark i s).primeFactors
  have e : P = (allPrimes x).filter fun p => word H x i p = some s := by
    ext q
    rw [mem_filter]
    unfold P
    rw [routing (legal h H) i a _ s.property q]
    exact and_congr_right fun _ => ⟨fun m => plain_inj _ _ m,fun m => congrArg RootBasis.plain m⟩
  have g : (roots H x).atMark i s = ∏ q ∈ P, q :=
    (Nat.prod_primeFactors_of_squarefree ((roots H x).free _ a _ s.property)).symm
  have z (q : ℕ) (m : q ∈ P) : (q:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors m).ne_zero
  rw [g,Nat.cast_prod,Real.log_prod z,sum_div,e,sum_filter]
  rfl

theorem total_log (h : Late x) (a : i ∈ (roots H x).labels) :
    axis x (word H x i) = log (integer (roots H x) i) / log x := by
  rw [integer,number (routing (legal h H)) a,prime_sum]
  rfl

theorem extremities : knot 0 = loEdge ∧ knot 105 = hiEdge := by
  norm_num [knot,loEdge,mesh,hiEdge]

theorem hat_same (k : ℕ) : hat k (knot k) = 1 := by simp [hat]
theorem hat_other {k j : ℕ} (ne : k ≠ j) : hat k (knot j) = 0 := by
  have d : mesh ≤ |knot j-knot k| := by
    rw [le_abs]
    unfold knot mesh
    rcases lt_or_gt_of_ne ne with a|a
    · left
      have l : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
      linarith only [l]
    · right
      have l : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      linarith only [l]
  exact max_eq_right (sub_nonpos.mpr ((one_le_div (by norm_num [mesh])).mpr d))

theorem nodal (a : Fin 106 → ℝ) (k : Fin 106) :
    (∑ j, a j * hat j.val (knot k.val)) = a k := by
  rw [sum_eq_single_of_mem k (mem_univ k),hat_same,mul_one]
  intro j _ h
  rw [hat_other (fun e => h (Fin.ext e)),mul_zero]

#print axioms coordinate
#print axioms nodal

end FullRoots
end
end PrimeWindows.Gap.Frequency
