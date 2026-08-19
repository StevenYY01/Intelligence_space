/-
  DepGraphGeneric.lean
  Emit the dependency edges of a development, read from elaborated proof terms.

  Layer 4 of the audit runbook. The edges are what the proofs use, not what an
  annotation claims they use, which is the reason for reading them here rather
  than from a blueprint.

  To use on another project: replace the import and set ROOT to the project's
  top-level namespace.

      import MyProject
      def ROOT : Name := `MyProject

  Then:
      lake env lean DepGraphGeneric.lean > /tmp/edges.txt

  One edge per line, "source TAB target": an edge from A to B means the
  statement or the proof of A mentions B. Lines beginning with "#" are
  declarations with no dependency inside the project, emitted so that isolated
  nodes are not lost.
-/
import IST                                   -- replace with your project

open Lean

/-- The project's top-level namespace. -/
def ROOT : Name := `IST                      -- replace with your namespace

/-- Compiler-generated auxiliaries, which would swamp the graph without
carrying mathematical content. -/
def isAuxiliary (s : String) : Bool :=
  let suffixes := [".rec", ".recOn", ".casesOn", ".noConfusion",
                   ".noConfusionType", ".sizeOf_spec", ".injEq", ".mk",
                   ".below", ".brecOn", ".ndrec", ".ofNat", ".toCtorIdx"]
  suffixes.any (fun t => s.endsWith t) || (s.splitOn "._").length > 1

def isOurs (n : Name) : Bool :=
  ROOT.isPrefixOf n && !isAuxiliary n.toString

/-- Constants of the project mentioned by a declaration, from both its
statement and its proof. The statement matters on its own: a theorem whose
conclusion mentions a definition depends on it whether or not the proof
unfolds it. -/
def depsOf (env : Environment) (n : Name) : List Name := Id.run do
  let some ci := env.find? n | return []
  let mut acc : NameSet := {}
  for c in ci.type.getUsedConstants do
    if isOurs c && c != n then acc := acc.insert c
  if let some v := ci.value? then
    for c in v.getUsedConstants do
      if isOurs c && c != n then acc := acc.insert c
  return acc.toList

open Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut collected : Array Name := #[]
  for (n, _) in env.constants.toList do
    if isOurs n then collected := collected.push n
  let sorted := collected.qsort (fun a b => a.toString < b.toString)
  let mut edges : Nat := 0
  for n in sorted do
    let ds := depsOf env n
    if ds.isEmpty then
      IO.println s!"# {n}"
    else
      for d in ds do
        IO.println s!"{n}\t{d}"
        edges := edges + 1
  IO.eprintln s!"declarations: {sorted.size}, edges: {edges}"
