/-
  ISTTest/Reports.lean
  Checks that read the environment rather than the source.

  A comment claiming a file has no incomplete proofs is an assertion nothing
  maintains: change the code and the compiler objects, change the comment and
  nothing happens. Worse, searching the source for the word counts those very
  comments, so a file annotated more carefully scores worse. These checks ask
  the environment instead.
-/
import IST

open Lean Elab Command

/-- A declaration belongs to this project when it was compiled from one of this
project's own modules, rather than when its name happens to begin with the
project's namespace. A negative control found the difference: a theorem placed
after `end IST` in one of the project's own files carries no `IST` prefix and
was invisible to a check that filtered on the prefix. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleFor? n with
  | some m => (`IST).isPrefixOf m || m == `IST
  | none   => true   -- declared in the file being elaborated

-- No declaration of this development contains an incomplete proof.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isOurs env n && !n.isInternalDetail then
      if let some v := ci.value? then
        if v.hasSorry then bad := bad.push n
  unless bad.isEmpty do
    throwError "declarations containing sorry: {bad}"

-- No declaration of this development is unsafe.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isOurs env n && !n.isInternalDetail then
      if ci.isUnsafe then bad := bad.push n
  unless bad.isEmpty do
    throwError "unsafe declarations: {bad}"
