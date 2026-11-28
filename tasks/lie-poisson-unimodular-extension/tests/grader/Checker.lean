/-
Grader for Lean 4 proof tasks.

  checker SUBMISSION.olean STATEMENT.olean DEFS_MODULE THEOREM...

* `SUBMISSION.olean` is the compiled solution, `STATEMENT.olean` the compiled original
  statement file (proofs replaced by `sorry`), both compiled by the grader itself.
* The submission must import `DEFS_MODULE` and may import only it and `Mathlib` modules.
* Every declaration of the submission is sent to the kernel again
  (`Lean.Kernel.Environment.replay`, the method of `lean4checker`).
* Each graded theorem must exist, be a theorem, have the statement of the original file
  (syntactically, or definitionally equal according to the kernel), and depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The last line of output is `SCORE p/q`, the number of graded theorems that pass.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- All axioms a constant depends on, computed in the kernel environment. -/
def axiomsOf (env : Kernel.Environment) (root : Name) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => throw <| IO.userError s!"unknown constant {n}"
    | some ci =>
      if ci matches .axiomInfo _ then axs := axs.push n
      todo := todo ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        todo := todo ++ v.getUsedConstants
      match ci with
      | .inductInfo v => todo := todo ++ v.ctors.toArray
      | .ctorInfo v => todo := todo.push v.induct
      | .recInfo v => todo := todo ++ v.all.toArray
      | _ => pure ()
  return axs

def report (passed total : Nat) : IO UInt32 := do
  IO.println s!"SCORE {passed}/{total}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let sub :: ref :: defsMod :: thms := args
    | IO.eprintln "usage: checker SUBMISSION.olean STATEMENT.olean DEFS_MODULE THEOREM..."
      return 2
  let total := thms.length
  initSearchPath (← findSysroot)
  let (subData, _) ← readModuleData sub
  let (refData, _) ← readModuleData ref
  if subData.isModule then
    IO.println "FAIL: the solution must not be a `module` file"
    return ← report 0 total
  let defsName := defsMod.toName
  unless subData.imports.any (·.module == defsName) do
    IO.println s!"FAIL: the solution must import {defsName}"
    return ← report 0 total
  for imp in subData.imports do
    let m := imp.module
    unless m == defsName || m.getRoot == `Mathlib || m == `Init do
      IO.println s!"FAIL: import of {m} is not allowed"
      return ← report 0 total
  let env ← importModules subData.imports {} (loadExts := false)
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for ci in subData.constants do
    if env.contains ci.name then
      IO.println s!"FAIL: {ci.name} is already declared in an imported module"
      return ← report 0 total
    newConsts := newConsts.insert ci.name ci
  let kenv ← try
      env.toKernelEnv.replay newConsts
    catch e =>
      IO.println s!"FAIL: the kernel rejects a declaration: {e}"
      return ← report 0 total
  let mut passed := 0
  for t in thms do
    let tn := t.toName
    let some refCi := refData.constants.find? (·.name == tn)
      | IO.println s!"FAIL {t}: not in the statement file"
        continue
    let some subCi := newConsts[tn]?
      | IO.println s!"FAIL {t}: missing"
        continue
    unless subCi matches .thmInfo _ do
      IO.println s!"FAIL {t}: not a theorem"
      continue
    let sameType := subCi.type == refCi.type ||
      Kernel.isDefEqGuarded (Environment.ofKernelEnv kenv) {} refCi.type subCi.type
    unless subCi.levelParams == refCi.levelParams && sameType do
      IO.println s!"FAIL {t}: the statement differs from the original"
      continue
    let axs ← axiomsOf kenv tn
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      IO.println s!"FAIL {t}: uses the axioms {bad.toList}"
      continue
    IO.println s!"PASS {t}"
    passed := passed + 1
  report passed total
