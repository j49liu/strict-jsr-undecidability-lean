import StrictStability
import Lean.Util.CollectAxioms

/-! Reject additional axioms in the project's declarations. This script is
separate from the library. It neither supplies facts nor changes elaboration. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`StrictStability).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        let axioms ← collectAxioms decl
        for name in axioms do
          unless allowed.contains name do
            throwError "{decl} uses unexpected axiom {name}"
        count := count + 1
  if count == 0 then throwError "No project declarations were checked"
  logInfo m!"Audited {count} declarations across {modules} modules."
