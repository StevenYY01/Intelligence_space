#!/usr/bin/env python3
"""
Keep the reasoning clean: every attempt that was made is recorded, every
refutation is a theorem, and nothing is left in the development that no result,
refutation or recorded attempt uses.

A finished formalisation shows the route that worked. The routes that did not
are where most of the understanding came from: a definition that made a theorem
vacuous, an axiom that turned out false, a lemma that was true only through a
junk value. If they are not recorded they are rediscovered; if they are left in
the code as unused lemmas they are mistaken for part of the argument. This
check asks for both halves.

1. The attempts log, between `<!-- attempts:begin -->` and
   `<!-- attempts:end -->`:

       | id | goal | approach | outcome | evidence | lesson |

   outcome is one of
     refuted     the approach or claim is false; evidence names a theorem of
                 the development whose statement is a negation
     superseded  replaced; evidence names what replaced it
     abandoned   given up; evidence says why (and names any Lean declaration
                 it mentions, which must exist)
     adopted     the route taken; evidence names its declarations
   Every row needs a lesson. Ids are unique.

   A second table, between `<!-- kept:begin -->` and `<!-- kept:end -->`,

       | declaration | why it is kept |

   lists results no cited statement uses that are kept on purpose: partial
   progress toward an unformalised result, a witness the text mentions without
   a number, an instance for downstream use. Each needs a reason.

2. Dead declarations. Every declaration of the project must be reachable,
   through the statements and proofs of project declarations, from a name cited
   in the given files: the correspondence table, the rigour record, the
   attempts log. A declaration nothing reaches is a leftover: delete it, or
   record the attempt it belongs to and cite it there. Auxiliary constants and
   those generated for a reached declaration (constructors, recursors,
   projections, equation lemmas) count as reached with it.

Usage:
    python3 check_reasoning.py --project PATH --root ROOT --attempts ATTEMPTS.md
        --project-root R1 [--project-root R2 ...] --cites FILE [FILE ...]
        [--floor N]

    --root          the module to import, which must make every name visible
    --project-root  a module root whose declarations must all be reached
    --cites         files whose Lean names are the roots of reachability: in a
                    markdown file the backticked names, in a Lean file every
                    qualified name with one of the prefixes (the pin reports and
                    the statement freeze cite this way)
    --name-prefix   namespace prefixes that identify the project's Lean names
    --floor         the least number of project declarations the check must see

Exit status 0 when the log is consistent and nothing is dead.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# In this repository lean_string lives in checkdecls.py, the name check.
from checkdecls import lean_string  # noqa: E402

MARK = "@@REASONING@@"
OUTCOMES = ("refuted", "superseded", "abandoned", "adopted")

QUERY = r"""import %(root)s

open Lean Meta Elab Command

-- A namespace of its own, so that no definition here clashes with one of
-- the imported project.
namespace LeanFormalVerification.ReasoningQuery

def projectRoots : List Name := [%(proots)s]

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun idx => env.header.moduleNames[idx.toNat]!

def inProject (env : Environment) (c : Name) : Bool :=
  match moduleOf env c with
  | some m => projectRoots.any (·.isPrefixOf m)
  | none => false

/-- Last components of constants Lean generates for a declaration. -/
def generated : List String := ["mk", "rec", "recOn", "casesOn", "noConfusion",
  "noConfusionType", "below", "brecOn", "binductionOn", "ibelow", "eq_def", "induct",
  "mutual_induct", "ext", "ext_iff", "injEq", "inj", "sizeOf_spec", "ctorIdx",
  "toCtorIdx", "ofNat", "toNat", "noConfusion_eq", "congr_simp"]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List String := [
    %(names)s]
  let rootNames := roots.map String.toName
  -- every declaration of the project
  let mut all : Array Name := #[]
  for idx in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if projectRoots.any (·.isPrefixOf m) then
      for n in env.header.moduleData[idx]!.constNames do
        all := all.push n
  -- reachability through statements and values, within the project
  let mut seen : NameSet := {}
  let mut stack : Array Name := (rootNames.filter env.contains).toArray
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo iv := ci then used := used ++ iv.ctors.toArray
    for c in used do
      if inProject env c && !seen.contains c then stack := stack.push c
  -- A simp lemma can be used by `simp` or `dsimp` without leaving a trace in
  -- the proof term, so it counts as reached; the number is reported.
  let simpSet ← liftTermElabM Meta.getSimpTheorems
  let isSimp (n : Name) : Bool := simpSet.isLemma (.decl n)
  let isGenerated (n : Name) : Bool :=
    n.isInternalDetail || env.isProjectionFn n || isSimp n ||
      (match n with
       | .str p s => seen.contains p && (generated.contains s || s.startsWith "eq_")
       | _ => false)
  let dead := all.filter fun n => !seen.contains n && !isGenerated n
  let mut info : Array (String × Json) := #[]
  for s in roots do
    let n := s.toName
    match env.find? n with
    | none => info := info.push (s, Json.mkObj [("found", false),
        ("module", env.header.moduleNames.contains n)])
    | some ci =>
      let neg ← liftTermElabM <| forallTelescope ci.type fun _ concl =>
        return concl.isAppOfArity ``Not 1 || concl.isConstOf ``False
      info := info.push (s, Json.mkObj [("found", true), ("negation", neg)])
  let people := all.filter fun n => !n.isInternalDetail && !env.isProjectionFn n
  let simpCount := (all.filter isSimp).size
  IO.println ("%(mark)s" ++ (Json.mkObj [
    ("declarations", Json.num people.size),
    ("simpLemmas", Json.num simpCount),
    ("dead", Json.arr (dead.map fun n => Json.str n.toString)),
    ("names", Json.mkObj info.toList)]).compress)

end LeanFormalVerification.ReasoningQuery
"""


def table(text, name, ncols):
    b, e = "<!-- %s:begin -->" % name, "<!-- %s:end -->" % name
    if text.count(b) != 1 or text.count(e) != 1:
        raise SystemExit("expected one %s and one %s" % (b, e))
    rows = []
    for line in text[text.index(b) + len(b):text.index(e)].splitlines():
        line = line.strip()
        if not line.startswith("|") or set(line) <= set("|-: "):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) != ncols:
            raise SystemExit("%s table: a row needs %d cells: %s" % (name, ncols, line))
        if cells[0].lower() in ("id", "declaration"):
            continue
        rows.append(cells)
    return rows


def lean_names(s, prefixes):
    out = []
    for t in re.findall(r"`([^`]+)`", s):
        if re.fullmatch(r"[\w.'\u2080-\u2089]+", t) and any(
                t.startswith(p + ".") for p in prefixes):
            out.append(t)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", required=True)
    ap.add_argument("--root", required=True)
    ap.add_argument("--attempts", required=True)
    ap.add_argument("--project-root", action="append", required=True)
    ap.add_argument("--name-prefix", action="append", required=True,
                    help="namespace prefixes that identify Lean names in the cited files")
    ap.add_argument("--cites", nargs="+", required=True)
    ap.add_argument("--floor", type=int, default=1)
    args = ap.parse_args()

    log_text = open(args.attempts, encoding="utf-8").read()
    rows = table(log_text, "attempts", 6)
    kept = table(log_text, "kept", 2)
    names = set()
    for path in args.cites + [args.attempts]:
        text = open(path, encoding="utf-8").read()
        if path.endswith(".lean"):
            # Module names in imports are not declarations.
            text = "\n".join(l for l in text.splitlines() if not l.startswith("import "))
            # A Lean file cites names in commands and quotations, not in backticks.
            pat = r"(?<![\w.])((?:%s)(?:\.[\w'\u2080-\u2089]+)+)" % "|".join(
                re.escape(p) for p in args.name_prefix)
            for m in re.finditer(pat, text):
                n = m.group(1)
                # In a message the compiler quotes a name as 'X'; the closing
                # quote is not part of it.
                if m.start() > 0 and text[m.start() - 1] == "'" and n.endswith("'"):
                    n = n[:-1]
                names.add(n)
        else:
            names.update(lean_names(text, args.name_prefix))
    if not names:
        raise SystemExit("no Lean names found in the cited files")

    src = QUERY % {
        "root": args.root,
        "proots": ", ".join("`" + r for r in args.project_root),
        "names": ",\n    ".join(lean_string(n) for n in sorted(names)),
        "mark": MARK,
    }
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="check_reasoning_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(src)
    try:
        r = subprocess.run(["lake", "env", "lean", path], cwd=args.project,
                           capture_output=True, text=True)
    finally:
        os.remove(path)
    out = r.stdout + r.stderr
    line = next((l for l in out.splitlines() if l.startswith(MARK)), None)
    if r.returncode != 0 or line is None:
        sys.stdout.write(out[-4000:])
        raise SystemExit("the environment query failed")
    data = json.loads(line[len(MARK):])
    info = data["names"]

    failures = []
    if data["declarations"] < args.floor:
        failures.append("THE CHECK SAW %d PROJECT DECLARATIONS; expected at least %d"
                        % (data["declarations"], args.floor))
    for n in sorted(names):
        if not info[n]["found"] and not info[n].get("module"):
            # A module name quoted in a Lean file is not a declaration.
            failures.append("CITED NAME DOES NOT RESOLVE: %s" % n)

    ids = set()
    for rid, goal, approach, outcome, evidence, lesson in rows:
        if rid in ids:
            failures.append("ATTEMPT ID USED TWICE: %s" % rid)
        ids.add(rid)
        if outcome not in OUTCOMES:
            failures.append("ATTEMPT %s: OUTCOME %r IS NOT ONE OF %s" % (rid, outcome, OUTCOMES))
            continue
        if not goal or not approach:
            failures.append("ATTEMPT %s: GOAL AND APPROACH ARE REQUIRED" % rid)
        if not lesson:
            failures.append("ATTEMPT %s HAS NO LESSON" % rid)
        ev = [n for n in lean_names(evidence, args.name_prefix) if n in info]
        if outcome == "refuted":
            if not any(info[n]["found"] and info[n]["negation"] for n in ev):
                failures.append("ATTEMPT %s IS RECORDED AS REFUTED BUT NAMES NO THEOREM WHOSE "
                                "STATEMENT IS A NEGATION" % rid)
        elif outcome in ("superseded", "adopted"):
            if not ev:
                failures.append("ATTEMPT %s IS %s BUT NAMES NO DECLARATION" % (rid, outcome.upper()))
        elif outcome == "abandoned" and not evidence.strip():
            failures.append("ATTEMPT %s IS ABANDONED WITHOUT A REASON" % rid)

    for decl, why in kept:
        ns = lean_names(decl, args.name_prefix)
        if not ns:
            failures.append("KEPT ROW NAMES NO DECLARATION: %s" % decl)
        if not why.strip():
            failures.append("KEPT ROW WITHOUT A REASON: %s" % decl)

    for n in data["dead"]:
        failures.append("DEAD DECLARATION: %s is reached by no cited result, refutation or "
                        "recorded attempt" % n)

    print("project declarations: %d (simp lemmas, reached through simp: %d); cited names: %d; "
          "attempts recorded: %d (refuted %d, superseded %d, abandoned %d, adopted %d); "
          "kept on purpose: %d; dead: %d" % (
              data["declarations"], data["simpLemmas"], len(names), len(rows),
              *[sum(1 for r in rows if r[3] == o) for o in OUTCOMES], len(kept),
              len(data["dead"])))
    for f in failures:
        print(f)
    if failures:
        return 1
    print("Every attempt is recorded with its evidence and lesson, and every declaration "
          "serves a cited result, a refutation or a recorded attempt.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
