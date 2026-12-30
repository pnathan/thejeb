import Lean
import Ste
import TidesExe

/-! Read the elaborated library, including local helper proofs. The Python
driver maps these records to source and checks coverage of the Lean modules. -/
open Lean Meta

namespace TheoremIndex

def inProject (mod : Name) : Bool :=
  (`Ste).isPrefixOf mod || mod == `TidesExe

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "constructor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

def refs (env : Environment) (e : Expr) : Array String :=
  e.getUsedConstants.filterMap fun n => do
    let i ← env.getModuleIdxFor? n
    guard (inProject env.header.moduleNames[i.toNat]!)
    return n.toString

def emit (out : IO.FS.Handle) (env : Environment) (mod : Name) (c : ConstantInfo) : MetaM Unit := do
  let r ← findDeclarationRangesCore? c.name
  let n := privateToUserName c.name
  let l := r.map (·.selectionRange.pos.line) |>.getD 0
  let col := r.map (·.selectionRange.pos.column) |>.getD 0
  let stop := r.map (·.range.endPos.line) |>.getD 0
  let v := c.value? true
  let body := (v.map (refs env)).getD #[]
  let stmt ← if c.isTheorem || (l > 0 && !n.isInternal) then
    pure (← ppExpr c.type).pretty
    else pure ""
  let doc ← if l > 0 && !n.isInternal then findDocString? env c.name else pure none
  let axs ← if c.isTheorem then collectAxioms c.name else pure #[]
  let row := Json.mkObj [
    ("id", toJson c.name.toString), ("name", toJson n.toString),
    ("module", toJson mod.toString), ("kind", toJson (kind c)),
    ("private", toJson (isPrivateName c.name)), ("internal", toJson n.isInternal),
    ("line", toJson l), ("col", toJson col), ("end", toJson stop),
    ("type", toJson stmt), ("doc", toJson (doc.getD "")),
    ("statement", toJson (refs env c.type)), ("body", toJson body),
    ("axioms", toJson (axs.map Name.toString))]
  out.putStrLn row.compress

set_option maxHeartbeats 0 in
run_meta do
  let some file ← IO.getEnv "STE_INDEX" | throwError "Set STE_INDEX to the output path"
  let out ← IO.FS.Handle.mk file .write
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless inProject mod do continue
    out.putStrLn (Json.mkObj [("imported", toJson mod.toString)]).compress
    for c in env.header.moduleData[i]!.constants do
      emit out env mod c
    out.flush

end TheoremIndex
