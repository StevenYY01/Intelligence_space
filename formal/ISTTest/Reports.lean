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
was invisible to a check that filtered on the prefix.

The constants are read module by module from the environment header, and
auxiliary ones are kept. Until v4.75 the checks skipped `Name.isInternalDetail`
names; a proof by `native_decide` adds an internal axiom
(`foo._native.native_decide.ax_1_1` on Lean v4.34.1), which that filter hid from
the axiom check. Found on another development, where a control showed it. -/
def ourConstants (env : Environment) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for idx in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if (`IST).isPrefixOf m then
      for n in env.header.moduleData[idx]!.constNames do
        out := out.push n
  return out

/-- The least number of declarations the checks must see; a root that no longer
matches the module names would otherwise leave them checking nothing. -/
def checkedFloor : Nat := 600

#eval show CommandElabM Unit from do
  let n := ((ourConstants (← getEnv)).filter fun n => !n.isInternalDetail).size
  unless n ≥ checkedFloor do
    throwError "the environment checks saw {n} declarations; expected at least {checkedFloor}"

/-- The value of a constant, theorems and opaque constants included.
`allowOpaque := true` is required: in Lean v4.34.1, unlike v4.29.0-rc8,
`value?` returns `none` for a theorem without it, and the check then reads no
proof at all. Found by the control that puts a `sorry` in one. -/
def valueOf (ci : ConstantInfo) : Option Expr := ci.value? (allowOpaque := true)

-- No constant of this development contains an incomplete proof, in its
-- statement or its value.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for n in ourConstants env do
    if let some ci := env.find? n then
      if ci.type.hasSorry || (valueOf ci).any (·.hasSorry) then bad := bad.push n
  unless bad.isEmpty do
    throwError "declarations containing sorry: {bad}"

-- No constant of this development is unsafe.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for n in ourConstants env do
    if let some ci := env.find? n then
      if ci.isUnsafe then bad := bad.push n
  unless bad.isEmpty do
    throwError "unsafe declarations: {bad}"

/-- The declared axioms of this development, beyond Lean's three. There is one,
in the matrix model, and no result cited in the paper depends on it. Until v4.75
there were three: the fidelity of Eq (65) was an uninterpreted constant and is
now defined, and an axiom asserting the decay of Eq (66), false for the defined
fidelity, was removed. Adding an
axiom anywhere in the development, used or not, changes this set and fails the
test; so does removing one without updating the list. The general
multi-dimensional model once declared seven axioms here, two of which
contradicted its own definitions, and nothing reported them because no cited
result depended on them. -/
def allowedAxioms : List Name :=
  [`IST.ConcreteModels.norm_trajectory]

-- The declared axioms of this development, auxiliary ones included, are exactly
-- the list above.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut found : Array Name := #[]
  for n in ourConstants env do
    if let some (.axiomInfo _) := env.find? n then found := found.push n
  let extra := found.filter (fun n => !allowedAxioms.contains n)
  let missing := allowedAxioms.filter (fun n => !found.contains n)
  unless extra.isEmpty && missing.isEmpty do
    throwError "declared axioms differ from the allowed list: not allowed {extra}, allowed but absent {missing}"

/-- Every axiom reachable from `roots` through the statements and values of the
constants they use, imported ones included, with for each axiom the constant
from which the traversal first reached it. One traversal with a shared visited
set, so every constant is read once. -/
def reachableAxioms (env : Environment) (roots : Array Name) :
    NameSet × NameMap Name := Id.run do
  let mut visited : NameSet := {}
  let mut parent : NameMap Name := {}
  let mut found : NameSet := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    if let .axiomInfo _ := ci then found := found.insert n
    let mut used := ci.type.getUsedConstants
    if let some v := valueOf ci then used := used ++ v.getUsedConstants
    if let .inductInfo iv := ci then used := used ++ iv.ctors.toArray
    for c in used do
      unless visited.contains c || parent.contains c do parent := parent.insert c n
      unless visited.contains c do stack := stack.push c
  return (found, parent)

/-- The chain by which the traversal reached `n`, from a constant of this
development. -/
def chainTo (parent : NameMap Name) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut cur := n
  for _ in [0:64] do
    match parent.find? cur with
    | some p => out := p :: out; cur := p
    | none => break
  return out

/-- Lean's three standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- The transitive check, added in v4.75. Every axiom any constant of this
-- development rests on, through any chain of imported constants, is one of
-- Lean's three or allowed above. The checks before see only this development's
-- modules; this one also sees `sorryAx`, `Lean.ofReduceBool` or
-- `Lean.trustCompiler` reached through a lemma of another module. A footprint
-- pin sees the same for the results it pins; this sees it for every
-- declaration. A declaration the kernel never checked is invisible to it, and
-- to every check here; `tools/replay_kernel.py` replays each module through the
-- kernel for that.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let (found, parent) := reachableAxioms env (ourConstants env)
  let bad := found.toList.filter fun a => !(standardAxioms.contains a || allowedAxioms.contains a)
  unless bad.isEmpty do
    let chains := bad.map fun a => " → ".intercalate ((chainTo parent a).map toString)
    throwError "axioms reachable from the checked code that are not allowed: {bad}\n{"\n".intercalate chains}"
