/-
  DepGraph.lean
  Emit the dependency edges between declarations of this development.

  The edges are read out of the elaborated proof terms, not written by hand.
  A blueprint whose `\uses` annotations are maintained by hand can drift from
  the code; this cannot, because it asks the environment which constants each
  proof actually mentions.

  Run with:
      lake env lean DepGraph.lean > /tmp/ist_edges.txt

  One edge per line, "source TAB target": an edge from A to B means the
  statement or the proof of A mentions B. Lines beginning with "#" are
  declarations with no dependency inside the development, emitted so that
  isolated nodes are not lost.
-/
import IST

open Lean

/-- Compiler-generated auxiliaries, which would swamp the graph without
carrying mathematical content. -/
def isAuxiliary (s : String) : Bool :=
  let suffixes := [".rec", ".recOn", ".casesOn", ".noConfusion",
                   ".noConfusionType", ".sizeOf_spec", ".injEq", ".mk",
                   ".below", ".brecOn", ".ndrec", ".ofNat", ".toCtorIdx"]
  suffixes.any (fun t => s.endsWith t) || (s.splitOn "._").length > 1

/-- Declarations of this development. -/
def isOurs (n : Name) : Bool :=
  (`IST).isPrefixOf n && !isAuxiliary n.toString

/-- Constants of this development mentioned by a declaration, from both its
statement and its proof. The statement matters on its own: a theorem whose
conclusion mentions a definition depends on it whether or not the proof
unfolds it. -/
def depsOf (env : Environment) (n : Name) : List Name := Id.run do
  let some ci := env.find? n | return []
  let mut acc : NameSet := {}
  for c in ci.type.getUsedConstants do
    if isOurs c && c != n then acc := acc.insert c
  -- `allowOpaque := true`: in Lean v4.34.1, unlike v4.29.0-rc8, `value?`
  -- returns `none` for a theorem without it, and every proof edge is lost.
  if let some v := ci.value? (allowOpaque := true) then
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
