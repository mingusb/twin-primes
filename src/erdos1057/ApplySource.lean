import Challenge
import CarmichaelGate
import Lean.Util.CollectAxioms

/-! In the pinned Erdős 1057 environment, the upstream statement is
definitionally equal to this counting limit. Apply the actual theorem. -/
namespace SingleBase.Gate
open Filter Topology

example : True ↔ Source := Bounty.target

theorem imported : Source := Bounty.target.mp trivial

theorem checked_limit :
    Tendsto (fun N : ℕ => Real.log (failures N).card / Real.log N) atTop (𝓝 1) :=
  full_exponent imported

theorem checked_obstruction {r : ℝ} (pos : 0 < r) (less : r < 1) :
    ¬ ∃ K : ℝ, ∃ᶠ N : ℕ in atTop, ((failures N).card:ℝ) ≤ K*(N:ℝ)^r :=
  no_power imported pos less

open Lean Elab Command in
run_cmd do
  for name in [``imported, ``checked_limit, ``checked_obstruction] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} for {name}"

#print axioms imported
#print axioms checked_limit
#print axioms checked_obstruction
end SingleBase.Gate
