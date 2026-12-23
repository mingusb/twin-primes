module
public import GramBase

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section
theorem from_table {b : Vec} (h : b 0 = 1) (x y : ℝ) :
    Base (core b x y - allowance x y) x y := by
  constructor
  · intro u v
    have r := guard_form first_guard.1 first_guard.2 x y u v
    linarith only [r,lower_zero h x y]
  · intro u v
    have r := guard_form second_guard.1 second_guard.2 x y u v
    simp only [border,minus,signed] at r ⊢
    linarith only [r,lower_single h x y]

theorem pointwise_table {b : Vec} (h : b 0 = 1) (x y u v : ℝ) :
    max 0 (signed x y u v) + allowance x y ≤ whole (vector b x y u v) := by
  rw [recover h]
  obtain ⟨p,q⟩ := from_table h x y
  exact (le_sub_iff_add_le.mp (max_le (by linarith only [p u v]) (by linarith only [q u v])))

theorem positive_table {b : Vec} (h : b 0 = 1) (x y u v : ℝ) :
    0 ≤ whole (vector b x y u v) ∧ signed x y u v ≤ whole (vector b x y u v) := by
  have p := pointwise_table h x y u v
  have a : 0 ≤ allowance x y := by unfold allowance; positivity
  exact max_le_iff.mp ((le_add_of_nonneg_right a).trans p)

theorem pointwise_changed {b : Vec} (h : b 0 = 1) (x y u v : ℝ) :
    max (Schur.guard*x^2) (signed x y u v) + allowance x y ≤ weight (core b x y) x y u v ∧
    2*signed x y u v - weight (core b x y) x y u v + allowance x y ≤ price*x^2 := by
  obtain ⟨r,s,t⟩ := Schur.compare (from_table h x y) u v
  simp only [weight] at r s t ⊢
  exact ⟨le_sub_iff_add_le.mp (max_le (by linarith only [r]) (by linarith only [s])),
    by linarith only [t]⟩

#print axioms pointwise_table
#print axioms positive_table
#print axioms pointwise_changed
