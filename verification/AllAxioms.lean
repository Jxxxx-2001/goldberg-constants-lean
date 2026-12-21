import Goldberg
import Lean

open Lean

/-- Inspect declarations by module, including private and generated names. -/
def localModule (m : Name) : Bool :=
  (`Goldberg).isPrefixOf m ||
  [`FirstAnnulusMatrix, `FirstAnnulusPaths, `ModularLambdaRatio, `ModularLambdaJ,
   `ModularLambdaCovering, `ModularLambdaCuspLabels, `ModularLambdaCuspCover].contains m

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !localModule m then continue
    modules := modules + 1
    let mut n : Nat := 0
    for c in md.constants do
      total := total + 1
      if let .thmInfo _ := c then
        n := n + 1
      let axioms ← collectAxioms c.name
      for ax in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
    count := count + n
    logInfo m!"{m}  declarations={md.constants.size}  theorem objects={n}"
  unless modules == 296 && count != 0 do
    throwError "unexpected scope {modules}, {count}"
  logInfo m!"PASS modules={modules} declarations={total} theorem objects={count}"
