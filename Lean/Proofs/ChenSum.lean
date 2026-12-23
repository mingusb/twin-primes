module
public import ChenCell

@[expose] public section


/-! Unroll the actual integer loops into a disjoint collection of
open cubes. Empty rows and the omission of cells with no certified
contribution are accounted for exactly. -/
namespace Calculator.ChenBridge.Mesh
open Calculator.ChenGrid Chambers Finset Decode
noncomputable section


abbrev Key := Σ _ : ℕ, Σ _ : ℕ, ℕ









end
end Calculator.ChenBridge.Mesh
