import A2ODA
import Lean

open Lean Elab Command

/-!
# A2ODA theorem axiom audit

Run from the project root:
  lake build
  lake env lean Verify.lean

Audit every theorem in imported A2ODA and A2ODA.* modules,
including auxiliary theorems. Non-theorem declarations are not
independent audit targets; their axiom dependencies are still
collected when used by an audited theorem.

This does not verify agreement with the mathematical paper.
Make sure A2ODA.lean imports all modules intended for verification.
-/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut skipped : Nat := 0
  let mut failed : Nat := 0
  for (decl, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      if let some modName := env.allImportedModuleNames[idx.toNat]? then
        if (`A2ODA).isPrefixOf modName then
          match info with
          | .thmInfo _ =>
            checked := checked + 1
            let axioms ← Lean.collectAxioms decl
            let unexpected := axioms.filter (fun a => !(allowed.contains a))
            if !unexpected.isEmpty then
              failed := failed + 1
              logError m!"[FAIL] {decl}: unexpected axioms {unexpected.toList}"
          | _ =>
            skipped := skipped + 1
  logInfo m!"A2ODA audit: {checked} theorems checked, {skipped} non-theorem declarations skipped, {failed} failures."
  if checked == 0 then
    throwError "No A2ODA theorems found. Check root imports and module names."
  if failed > 0 then
    throwError "A2ODA theorem axiom audit FAILED."
  logInfo "PASS: all audited theorems depend only on standard Lean axioms."