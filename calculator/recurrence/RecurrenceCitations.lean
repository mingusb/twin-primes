import SixGrid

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

run_cmd auditOne `Progressions `Excess.dyadic
run_cmd auditOne `Progressions `same_wheel
run_cmd auditOne `Sieve50 `fromBV
run_cmd auditOne `Certified `positive50
run_cmd auditOne `Certified `hits50
run_cmd auditOne `Certified `all_lengths
run_cmd auditOne `Certified `three_classes
run_cmd auditOne `Certified `paired_floor
run_cmd auditOne `Certified `after_million
run_cmd auditOne `Certified `explicit_million
run_cmd auditOne `SixGrid `after
run_cmd auditOne `SixGrid `least
run_cmd auditOne `SixGrid `sharp
