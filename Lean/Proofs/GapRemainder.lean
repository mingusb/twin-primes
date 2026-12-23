module
public import GapFolded

@[expose] public section


/-! Bound the total error from all unmatched sites by a telescoping
series. This step needs no result on the density of primes. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

theorem remainder_step {a : ℕ} (ha : 1 < a) :
    remnant a ≤ ((a-1:ℕ):ℝ)⁻¹ - (a:ℝ)⁻¹ := by
  unfold remnant r
  rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
  have high : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  have e : (0:ℝ) < a := by linarith
  have d : 0 < (a:ℝ)-1 := by linarith
  field_simp
  linarith

theorem remainder_sum {w : ℕ} (hw : 0 < w) {P : Finset ℕ} (large : ∀ p ∈ P, w < p) :
    ∑ p ∈ P, remnant p ≤ (w:ℝ)⁻¹ := by
  have h {b : ℕ} (wb : w ≤ b) (high : ∀ p ∈ P, p ≤ b) :
      ∑ p ∈ P, remnant p ≤ (w:ℝ)⁻¹ - (b:ℝ)⁻¹ := by
    induction P using Finset.induction_on_max generalizing b with
    | empty =>
      rw [sum_empty]
      exact sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast hw) (by exact_mod_cast wb))
    | insert a s lt ih =>
      have h := large _ (mem_insert_self a s)
      have j := high _ (mem_insert_self a s)
      have u := ih (fun n m => large n (mem_insert_of_mem m))
        (by omega : w ≤ a-1) (fun n m => Nat.le_sub_one_of_lt (lt _ m))
      have step := remainder_step (by omega : 1 < a)
      have inv : (b:ℝ)⁻¹ ≤ (a:ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast j)
      rw [sum_insert (by intro m; exact (lt_irrefl a) (lt a m))]
      linarith only [step,u,inv]
  have m := h (le_max_left w (P.sup id))
    (fun p a => le_trans (le_sup (f := id) a) (le_max_right ..))
  exact m.trans (sub_le_self _ (by positivity))

#print axioms remainder_step
#print axioms remainder_sum
end
end PrimeWindows.Gap.Bare
