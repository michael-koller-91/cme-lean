module

import Lean
import all Main
import all GeneralLikelihood
import all EndToEnd
import all JointGMMNoise
import all WeightedL1ApproxByGMM

open Lean

/-!
# Definitions Placement Check

Ensures that no non-theorem declarations (`def`, `abbrev`, `structure`, `inductive`,
`class`, `instance`, `opaque`, `axiom`) are defined in `Main` or `WeightedL1ApproxByGMM`;
all such definitions belong in `Definitions.lean`.
-/

/-- Returns `true` for compiler/elaborator auxiliary names generated automatically
inside theorems (not user-written definitions). -/
private def isAuxDefName (n : Name) : Bool :=
  n.isInternalDetail ||
    match n with
    | .str _ s =>
      s.startsWith "_proof_" || s.startsWith "match_" || s.startsWith "eq_" ||
        s.startsWith "recOn" ||
        s.startsWith "_sunfold" ||
        s.startsWith "_cstage"
    | _ => false

#eval
  show MetaM Unit from do
    let env ← getEnv
    let mods : Array Name := #[`Main, `GeneralLikelihood, `EndToEnd, `JointGMMNoise, `WeightedL1ApproxByGMM]
    let mut offenders : Array (Name × Name × String) := #[]
    for modName in mods do
      let some idx := env.getModuleIdx? modName
        | throwError "module {modName} not found in environment"
      let modData := env.header.moduleData[idx.toNat]!
      for ci in modData.constants do
        let userName := privateToUserName ci.name
        if isAuxDefName userName then
          continue
        match ci with
        | .thmInfo _ =>
          continue
        | .defnInfo _ =>
          offenders := offenders.push (modName, userName, "def")
        | .opaqueInfo _ =>
          offenders := offenders.push (modName, userName, "opaque")
        | .inductInfo _ =>
          offenders := offenders.push (modName, userName, "inductive")
        | .axiomInfo _ =>
          offenders := offenders.push (modName, userName, "axiom")
        | _ =>
          continue
    unless offenders.isEmpty do
      let msg := String.intercalate "\n" <| offenders.toList.map fun (m, n, k) => s!"  {m}: {k} {n}"
      throwError "Found non-theorem declarations outside Definitions.lean:\n{msg}"
