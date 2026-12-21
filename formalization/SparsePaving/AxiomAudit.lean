import SparsePaving
import Lean.Util.CollectAxioms

/-! Audit transitive proof dependencies. This does not certify the correspondence
between the formal definitions and the intended manuscript statements. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    let projectName := userName.toString.startsWith "SparsePaving."
    if projectName && info.isAxiom then
      throwError "Unexpected mathematical axiom {name}"
    if projectName && info.isTheorem then
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      logInfo m!"AXIOM_AUDIT {name}: {axioms.toList}"
      total := total + 1
  if total == 0 then
    throwError "No project theorem was checked"
  logInfo m!"AXIOM_AUDIT_PASS checked={total}"
