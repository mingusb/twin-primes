module
public import ChenSum
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-! The actual integrals for the finite patches of the two corrections.
Every cube is open, and interiors of distinct cubes are disjoint. -/
namespace Calculator.ChenBridge.Mesh
open Calculator.ChenGrid Chambers Decode MeasureTheory Set
noncomputable section

def side (i : ℕ) := Ioo ((i:ℝ)/896) (((i:ℝ)+1)/896)
def cube (p : Key) := side p.1 ×ˢ side p.2.1 ×ˢ side p.2.2













structure Legal (a : Bool) (s : Finset Key) (d : Key → ℝ) : Prop where
  separate : (s : Set Key).PairwiseDisjoint cube
  interior : ∀ p ∈ s, ∀ x ∈ cube p, Inside a x.1 x.2.1 x.2.2
  positive : ∀ p ∈ s, 0 < d p
  levels : ∀ p ∈ s, Valid a p.1 p.2.1 p.2.2 (d p)



variable {F : ℝ → ℝ} {a : Bool} {p : Key}






end
end Calculator.ChenBridge.Mesh
