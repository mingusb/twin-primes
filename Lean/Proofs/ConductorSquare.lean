module
public import PoleSupport

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

/-- At a prime dividing n the local character matrix has an
extra positive diagonal entry. At the other primes it has rank one.
The product can be bounded below without diagonalizing a matrix. -/
def form (s t : Finset ℕ) (a : ℕ → ℝ) (u w : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :=
  ∑ d ∈ t, ∑ e ∈ t, a d*a e*
    ∏ l ∈ s, (u l d*u l e+c l*(w l d*w l e))

def column (s t : Finset ℕ) (a : ℕ → ℝ) (u : ℕ → ℕ → ℝ) :=
  ∑ d ∈ t, a d * ∏ l ∈ s, u l d

theorem split_form (s t : Finset ℕ) (a : ℕ → ℝ) (u w : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) {i : ℕ} (hi : i ∉ s) :
    form (insert i s) t a u w c =
      form s t (fun d => a d*u i d) u w c +
      c i * form s t (fun d => a d*w i d) u w c := by
  unfold form
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_insert hi]
  ring

theorem tensor (s t : Finset ℕ) (a : ℕ → ℝ) (u w : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    column s t a u ^ 2 ≤ form s t a u w c := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp only [form,column,sq,sum_mul_sum]
    exact le_of_eq (by simp)
  | @insert i s hi ih =>
    rw [split_form _ _ _ _ _ _ hi]
    have x := hc i (mem_insert_self ..)
    have k : ∀ j ∈ s, 0 ≤ c j := fun j h => hc j (mem_insert_of_mem h)
    have y := (sq_nonneg _).trans (ih (fun d => a d * w i d) k)
    have e : column (insert i s) t a u = column s t (fun d => a d * u i d) u := by
      simp [column, prod_insert hi, mul_assoc]
    rw [e]
    exact (ih _ k).trans (le_add_of_nonneg_right (mul_nonneg x y))

#print axioms tensor
end
end PrimeWindows.Brun.Pole.Gu
