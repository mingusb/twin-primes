import Lean
import Strip.Joint
import Strip.LevelClaim
import Strip.LevelOpt
import Strip.LevelPrices
import Strip.LevelSweep
import Strip.SurvivorObstruction
import Strip.TripleSeries

open Lean
set_option maxRecDepth 12000
set_option maxHeartbeats 0
/-- Find the unique theorem with this suffix *in its named module*.
A citation to a theorem that moved, or a collision, must be reviewed. -/
private def auditOne (moduleName suffix : Name) : Elab.Command.CommandElabM Unit := do
  let h := (← getEnv).header
  let some i := h.moduleNames.idxOf? moduleName
    | throwError "Module not loaded {moduleName}"
  let found := h.moduleData[i]!.constants.filter fun c =>
    c.name == suffix || c.name.toString.endsWith ("." ++ suffix.toString)
  unless found.size == 1 do
    throwError "Expected one match for {moduleName} / {suffix}, got {found.map (·.name)}"
  let .thmInfo v := found[0]! | throwError "Expected a theorem {moduleName} / {suffix}"
  let ax ← collectAxioms v.name
  let unexpected := ax.filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in {v.name} {unexpected}"
  logInfo m!"cited|{moduleName}|{suffix}|{v.name}|{String.intercalate "," (ax.toList.map Name.toString)}"


run_cmd auditOne `Strip.Joint `combined
run_cmd auditOne `Strip.LevelClaim `every_level
run_cmd auditOne `Strip.LevelOpt `best
run_cmd auditOne `Strip.LevelOpt `endpoint_value
run_cmd auditOne `Strip.LevelPrices `first_tick
run_cmd auditOne `Strip.LevelSweep `simultaneous
run_cmd auditOne `Strip.SurvivorObstruction `main_cap
run_cmd auditOne `Strip.SurvivorObstruction `signed_close
run_cmd auditOne `Strip.SurvivorObstruction `obstruction
run_cmd auditOne `Strip.TripleSeries `enclosed
run_cmd auditOne `Strip.TripleSeries `explicit
