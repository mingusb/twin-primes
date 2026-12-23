module
public import ChenOptions

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues

open PrimeWindows.Regions.UnionPrice

theorem grid_certificate : denseJ ≤ saving := dense_cells

theorem cheaper {c d z : ℝ} (h : Cost c z) (b : d ≤ z) : Cost c d := by
  intro η e
  filter_upwards [h η e] with x a
  exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [b]) (forecast_ge x))

/-- Pass from three estimates for the prime products to all three
conclusions. The integrals and both optimizations are internal. -/
theorem route {g : ℝ} (s : Rows) (h : Ordinary) (p : 0 ≤ g)
    (r : After extra (scaled g))
    (a : Price r12 K (deduction 420 1680 1680))
    (b : Price r13 K (deduction 700 1440 1440))
    (c : Price r14 K (deduction 1440 1680 0))
    (q : g ≤ crossing K denseJ → Cost g 0)
    (e : StripPrice 3 4 (min g K)) (f : StripPrice 3372 5000 (min g K)) :
    LargePool 1.288370991895976 ∧ SmallPool 0.35321752293967 ∧
    Supply 3372 5000 0.00783269989690 := by
  have i : Inputs g := ⟨s,h,p,r,cheaper (combine a b c) grid_certificate⟩
  exact ⟨envelope i q,stronger i e f⟩
#print axioms route

end
end Calculator.ChenCharge
