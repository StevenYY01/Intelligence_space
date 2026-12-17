#!/usr/bin/env python3
"""
Three checks a mathematician makes of a formal statement that a kernel does not,
each made mechanical by asking the compiled environment.

1. Junk values. Lean totalises partial operations: x / 0 = 0, Real.log 0 = 0,
   Real.sqrt (-1) = 0, sSup of an unbounded set of reals is 0, a derivative
   where none exists is 0, n - m on the naturals stops at 0, minpoly is 0 at
   an element that is not integral, Module.finrank is 0 in infinite
   dimension. A statement that uses one where the junk value is reachable can
   be true for a reason the paper never intended, or say less than it appears
   to. The environment is
   asked for every partial operation in the statement of each principal result,
   and in the values of the project definitions the statement uses, through any
   chain of them; each must have a row saying what guards it. A row for a
   definition's operation is keyed by the definition.

2. Necessity of hypotheses. For each hypothesis of a principal result, the
   environment says whether the proof uses it. A hypothesis the proof does not
   use is not necessary, whatever the paper says, and the row must say so. A
   hypothesis recorded as necessary must name a counterexample: a theorem in
   the development whose statement is the negation of the result with that
   hypothesis removed, every other binder kept, so that it shows the result
   fails without it at a model satisfying the rest. A negation at one model
   does not: it leaves open whether that model meets the other hypotheses.
   Otherwise the row says the question is open, and why.

3. Definitions in statements. Every definition of the project that occurs in
   the statement of a principal result is something a reader must understand
   to know what was proved. Each must have a row naming at least one theorem
   that characterises it (whose statement mentions it), and what it is anchored
   to: a Mathlib notion it was proved equal to, or `none` with a reason.

The tables live in one file, between markers:

    <!-- junk:begin -->
    | declaration | operation | carrier | guard |
    <!-- junk:end -->
      carrier is the type a polymorphic operation acts on, such as Real or
      Nat, and `-` for an operation with none, such as Real.log
      guard is `hypothesis h` (h a hypothesis of the declaration),
      `lemma X` (X resolves), or `harmless: reason`; for the first two,
      the names come before the first colon and the reason after it

    <!-- necessity:begin -->
    | declaration | hypothesis | status | evidence |
    <!-- necessity:end -->
      status is necessary, structural, unnecessary or open; a necessary row
      names a counterexample `X`, whose statement must be `¬ Q` with `Q` the
      result with that hypothesis removed and every other binder kept,
      universes set to zero, up to definitional unfolding; a structural row
      is for a hypothesis the rest of the statement mentions, such as an
      instance the conclusion needs in order to be stated, and the
      environment confirms it does; an unnecessary row says `unused in the
      proof` or names a theorem `X` proving the result without it; an open
      row gives a reason. A hypothesis is named by its binder name, or for an anonymous
      instance by its type in square brackets.

    <!-- definitions:begin -->
    | definition | characterised by | anchored to |
    <!-- definitions:end -->

Usage:
    python3 check_rigour.py --project PATH --root ROOT --table RIGOUR.md
        --project-root R1 [--project-root R2 ...] --principal N1 [N2 ...]

    --root          the module to import, which must make every name visible
    --project-root  a module root of the project; definitions from these count
    --principal     the principal results; their statements are audited

Exit status 0 when every table is complete and consistent with the environment.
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

MARK = "@@RIGOUR@@"

QUERY = r"""import %(root)s

open Lean Meta Elab Command

-- A namespace of its own, so that no definition here clashes with one of
-- the imported project.
namespace LeanFormalVerification.RigourQuery

def partialHeads : List Name := [`HDiv.hDiv, `Div.div, `Inv.inv, `HSub.hSub, `Sub.sub,
  `Nat.sub, `Nat.pred, `Int.toNat, `Real.log, `Real.logb, `Real.sqrt, `NNReal.sqrt,
  `Real.rpow, `HPow.hPow, `Real.arcsin, `Real.arccos, `Real.tan, `SupSet.sSup, `InfSet.sInf,
  `sSup, `sInf, `iSup,
  `iInf, `deriv, `fderiv, `derivWithin, `fderivWithin, `MeasureTheory.integral,
  `intervalIntegral, `tsum, `tprod, `limUnder, `lim, `Real.toNNReal, `ENNReal.toReal,
  `ENNReal.toNNReal, `HMod.hMod, `Mod.mod, `minpoly, `Module.finrank, `Nat.card, `orderOf,
  `Ring.inverse, `Function.invFun, `Polynomial.modByMonic, `Polynomial.divByMonic]

def polymorphic : List Name := [`HDiv.hDiv, `Div.div, `Inv.inv, `HSub.hSub, `Sub.sub,
  `HPow.hPow, `SupSet.sSup, `InfSet.sInf, `sSup, `sInf, `iSup, `iInf, `HMod.hMod, `Mod.mod]

def carrierOf (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => n.toString
  | _ => "?"

partial def partialOps (e : Expr) (acc : Array (Array String)) : Array (Array String) :=
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let acc := match f with
      | .const n _ =>
        if partialHeads.contains n then
          -- Only the heads that are polymorphic in their carrier have one; for
          -- the rest (Real.log, deriv, ...) the first argument is a value.
          let c1 := if polymorphic.contains n then
              (if h : 0 < args.size then carrierOf args[0] else "") else ""
          let c2 := if n == `HPow.hPow then (if h : 1 < args.size then carrierOf args[1] else "") else ""
          acc.push #[n.toString, c1, c2]
        else acc
      | _ => acc
    args.foldl (fun a x => partialOps x a) (partialOps f acc)
  | .lam _ t b _ => partialOps b (partialOps t acc)
  | .forallE _ t b _ => partialOps b (partialOps t acc)
  | .letE _ t v b _ => partialOps b (partialOps v (partialOps t acc))
  | .mdata _ x => partialOps x acc
  | .proj _ _ x => partialOps x acc
  | _ => acc

/-- For each leading lambda of a proof term, whether its variable occurs in the
rest of the term, binder types of later lambdas included. -/
partial def usedLambdas (e : Expr) (acc : Array Bool) : Array Bool :=
  match e with
  | .lam _ _ b _ => usedLambdas b (acc.push (b.hasLooseBVar 0))
  | .mdata _ x => usedLambdas x acc
  | _ => acc

def projectRoots : List Name := [%(proots)s]

def inProject (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => projectRoots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
  | none => false

/-- A definition of the project. The projections of a structure or class are
excluded: they are the primitive notions of the axioms that the structure
states, and the structure is what characterises them. -/
def isProjectDef (env : Environment) (c : Name) : Bool :=
  inProject env c && !env.isProjectionFn c && (match env.find? c with
    | some (.defnInfo _) => true
    | _ => false)

/-- The project definitions reachable from `start` through the values of
project definitions: what a statement means once its definitions are unfolded. -/
def defClosure (env : Environment) (start : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut stack := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    out := out.push n
    if let some ci := env.find? n then
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      for c in used do
        if isProjectDef env c && !seen.contains c then stack := stack.push c
  return out

/-- The negated statement of a counterexample: `Q` for `¬ Q` or `Q → False`. -/
def negatedBody (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Not 1 then some ty.appArg!
  else if ty.isForall && ty.bindingBody!.isConstOf ``False && !ty.bindingBody!.hasLooseBVars then
    some ty.bindingDomain!
  else none

/-- The indices `i` such that the statement `ty` with its `i`-th binder removed is
definitionally the statement `q`. A binder that a later binder or the conclusion
mentions cannot be removed. Every universe is set to zero on both sides. -/
def droppedMatches (ty q : Expr) : MetaM (Array Nat) :=
  forallTelescope ty fun xs concl => do
    let mut out : Array Nat := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let later ← (xs.extract (i + 1) xs.size).mapM fun y => do
        return (← y.fvarId!.getDecl).type
      if (later.push concl).any fun t => t.containsFVar x.fvarId! then continue
      let rest := (xs.toList.eraseIdx i).toArray
      let d ← mkForallFVars rest concl
      if ← withNewMCtxDepth (isDefEq d q) then out := out.push i
    return out

def zeroLevels (ci : ConstantInfo) : Expr :=
  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => Level.zero)

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- Pairs (principal result, counterexample named in a necessity row).
  let pairs : List (String × String) := [
    %(pairs)s]
  let mut dropped : Array Json := #[]
  for (p, c) in pairs do
    match env.find? p.toName, env.find? c.toName with
    | some pc, some cc =>
      let found ← match negatedBody (zeroLevels cc) with
        | some q => liftTermElabM <| droppedMatches (zeroLevels pc) q
        | none => pure #[]
      dropped := dropped.push (Json.arr #[Json.str p, Json.str c,
        Json.arr (found.map fun i => toJson i)])
    | _, _ => pure ()
  IO.println ("%(mark)sDROP" ++ (Json.arr dropped).compress)
  let names : List String := [
    %(names)s]
  let mut out : Array (String × Json) := #[]
  for s in names do
    let n := s.toName
    match env.find? n with
    | none => out := out.push (s, Json.mkObj [("found", false)])
    | some ci =>
      let ops := partialOps ci.type #[]
      let used := match ci.value? (allowOpaque := true) with
        | some v => usedLambdas v #[]
        | none => #[]
      let (binders, isNeg) ← liftTermElabM <| forallTelescope ci.type fun xs concl => do
        let mut bs : Array Json := #[]
        let mut i := 0
        for x in xs do
          let d ← x.fvarId!.getDecl
          let isP ← Meta.isProp d.type
          let later ← (xs.extract (i + 1) xs.size).mapM fun y => do
            return (← y.fvarId!.getDecl).type
          let inType := (later.push concl).any fun t => t.containsFVar x.fvarId!
          let isThm := match ci with | .thmInfo _ => true | _ => false
          let usedStr := if isThm then
              (if h : i < used.size then (if used[i] then "yes" else "no") else "unknown")
            else "n/a"
          let nm := d.userName.eraseMacroScopes.toString
          -- An anonymous hypothesis, such as the premise of an arrow in the
          -- conclusion, is part of what is claimed, not a hypothesis of the
          -- result; an anonymous instance is a hypothesis.
          let anonymous := d.userName.hasMacroScopes && !d.binderInfo.isInstImplicit
          let ty := toString (← ppExpr d.type)
          bs := bs.push (Json.arr #[Json.str nm, Json.str ty, Json.bool (isP && !anonymous),
            Json.str usedStr, Json.bool d.binderInfo.isInstImplicit, Json.bool inType])
          i := i + 1
        let neg := concl.isAppOfArity ``Not 1 || concl.isConstOf ``False
        return (bs, neg)
      let defs := ci.type.getUsedConstants.filter (isProjectDef env)
      let closure := defClosure env defs
      let mut defOps : Array Json := #[]
      for d in closure do
        if let some dc := env.find? d then
          if let some v := dc.value? (allowOpaque := true) then
            for o in partialOps v #[] do
              defOps := defOps.push (Json.arr (#[Json.str d.toString] ++ o.map Json.str))
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | _ => "other"
      out := out.push (s, Json.mkObj [("found", true), ("kind", kind),
        ("partial", Json.arr (ops.map fun o => Json.arr (o.map Json.str))),
        ("binders", Json.arr binders), ("negation", isNeg),
        ("typeConstants", Json.arr (ci.type.getUsedConstants.map fun c => Json.str c.toString)),
        ("projectDefs", Json.arr (defs.map fun c => Json.str c.toString)),
        ("unfolded", Json.arr (closure.map fun c => Json.str c.toString)),
        ("definitionPartial", Json.arr defOps)])
  IO.println ("%(mark)s" ++ (Json.mkObj (out.toList)).compress)

end LeanFormalVerification.RigourQuery
"""

# Which occurrences count. A subtraction is partial only where it truncates; a
# power only with a real exponent; a supremum only in a conditionally complete
# lattice, where an unbounded or empty set gives a junk value; a remainder only
# on the integers, where `n % 0 = n`. The heads without a carrier always count:
# `minpoly` is 0 at an element that is not integral, `Module.finrank` and
# `Nat.card` are 0 on an infinite carrier, `orderOf` is 0 at an element of
# infinite order, `Ring.inverse` is 0 at a non-unit, `Function.invFun` picks an
# arbitrary value off the range, and division by a polynomial that is not monic
# returns the dividend or zero.
TRUNCATING = {"Nat", "NNReal", "ENNReal"}
COND_COMPLETE = {"Real", "Nat", "Int", "NNReal", "Rat"}
INTEGRAL = {"Nat", "Int"}


def counts(op, c1, c2):
    if op in ("HSub.hSub", "Sub.sub"):
        return c1 in TRUNCATING
    if op in ("HMod.hMod", "Mod.mod"):
        return c1 in INTEGRAL
    if op == "HPow.hPow":
        return c2 == "Real"
    if op in ("sSup", "sInf", "iSup", "iInf", "SupSet.sSup", "InfSet.sInf"):
        return c1 in COND_COMPLETE
    return True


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
        if cells[0].lower() in ("declaration", "definition"):
            continue
        rows.append(cells)
    return rows


def ticks(s):
    return re.findall(r"`([^`]+)`", s)


def lean_names(s):
    """The backticked Lean names in a cell: qualified identifiers, not formulas."""
    return [t for t in ticks(s) if "." in t and re.fullmatch(r"[\w.'\u2080-\u2089]+", t)]


def query(project, root, proots, names, pairs):
    src = QUERY % {
        "root": root,
        "proots": ", ".join("`" + r for r in proots),
        "names": ",\n    ".join(lean_string(n) for n in sorted(names)),
        "pairs": ",\n    ".join("(%s, %s)" % (lean_string(p), lean_string(c))
                                 for p, c in sorted(pairs)),
        "mark": MARK,
    }
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="check_rigour_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(src)
    try:
        r = subprocess.run(["lake", "env", "lean", path], cwd=project,
                           capture_output=True, text=True)
    finally:
        os.remove(path)
    out = r.stdout + r.stderr
    line = next((l for l in out.splitlines()
                 if l.startswith(MARK) and not l.startswith(MARK + "DROP")), None)
    drop = next((l for l in out.splitlines() if l.startswith(MARK + "DROP")), None)
    if r.returncode != 0 or line is None or drop is None:
        sys.stdout.write(out[-4000:])
        raise SystemExit("the environment query failed")
    dropped = {(p, c): idx for p, c, idx in json.loads(drop[len(MARK + "DROP"):])}
    return json.loads(line[len(MARK):]), dropped


def binder_key(b):
    name, ty, _, _, inst, _ = b
    return "[%s]" % ty if inst or name in ("inst", "") else name


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", required=True)
    ap.add_argument("--root", required=True)
    ap.add_argument("--table", required=True)
    ap.add_argument("--project-root", action="append", required=True)
    ap.add_argument("--principal", nargs="+", required=True)
    args = ap.parse_args()

    text = open(args.table, encoding="utf-8").read()
    junk = table(text, "junk", 4)
    nec = table(text, "necessity", 4)
    defs = table(text, "definitions", 3)

    names = set(args.principal)
    for d, _, _, guard in junk:
        names.add(d.strip("`"))
        if guard.startswith("lemma"):
            names.update(lean_names(guard))
    pairs = set()
    for d, _, s, ev in nec:
        names.add(d.strip("`"))
        names.update(lean_names(ev))
        if s.strip() == "necessary":
            pairs.update((d.strip("`"), c) for c in lean_names(ev))
    for d, ch, anc in defs:
        names.add(d.strip("`"))
        names.update(lean_names(ch))
    info, dropped = query(args.project, args.root, args.project_root, names, pairs)

    failures = []
    missing = sorted(n for n in names if not info[n]["found"])
    for n in missing:
        failures.append("DECLARATION DOES NOT RESOLVE: %s" % n)

    # 1. junk values
    need = set()
    for p in args.principal:
        if not info[p]["found"]:
            continue
        for op, c1, c2 in info[p]["partial"]:
            if counts(op, c1, c2):
                need.add((p, op, (c1 if op != "HPow.hPow" else c2) or "-"))
        # A partial operation inside a definition the statement uses is in the
        # statement once the definition is unfolded; the row is the definition's.
        for d, op, c1, c2 in info[p]["definitionPartial"]:
            if counts(op, c1, c2):
                need.add((d, op, (c1 if op != "HPow.hPow" else c2) or "-"))
    have = {}
    for d, op, carrier, guard in junk:
        key = (d.strip("`"), op.strip("`"), carrier.strip("`"))
        have[key] = guard
        decl = key[0]
        if guard.startswith("hypothesis"):
            # The hypotheses are named before the first colon; after it, the reason.
            hs = ticks(guard.split(":", 1)[0])
            if info.get(decl, {}).get("kind") == "def":
                failures.append("JUNK GUARD ON DEFINITION %s NAMES A HYPOTHESIS; A DEFINITION "
                                "HAS NONE: %s" % (decl, guard))
                continue
            bnames = {binder_key(b) for b in info.get(decl, {}).get("binders", [])}
            if not hs or any(h not in bnames for h in hs):
                failures.append("JUNK GUARD NAMES NO HYPOTHESIS OF %s: %s" % (decl, guard))
        elif guard.startswith("lemma"):
            if not lean_names(guard):
                failures.append("JUNK GUARD NAMES NO LEMMA: %s" % guard)
        elif guard.startswith("harmless:"):
            if not guard[len("harmless:"):].strip():
                failures.append("JUNK GUARD WITHOUT A REASON: %s %s" % (decl, op))
        else:
            failures.append("JUNK GUARD OF UNKNOWN FORM: %s" % guard)
    for key in sorted(need - set(have)):
        failures.append("PARTIAL OPERATION WITH NO GUARD: %s uses %s on %s" % key)
    for key in sorted(set(have) - need):
        failures.append("JUNK ROW FOR AN OPERATION NOT IN ANY AUDITED STATEMENT: %s %s %s" % key)

    # 2. necessity
    rows = {(d.strip("`"), h.strip("`")): (s.strip(), ev) for d, h, s, ev in nec}
    for p in args.principal:
        if not info[p]["found"]:
            continue
        for idx, b in enumerate(info[p]["binders"]):
            if not b[2]:
                continue
            k = binder_key(b)
            used = b[3]
            if (p, k) not in rows:
                failures.append("HYPOTHESIS WITH NO NECESSITY ROW: %s, %s (used in the proof: %s)"
                                % (p, k, used))
                continue
            status, ev = rows[(p, k)]
            if status not in ("necessary", "structural", "unnecessary", "open"):
                failures.append("UNKNOWN STATUS %r FOR %s, %s" % (status, p, k))
            elif status == "structural":
                if not b[5]:
                    failures.append("STRUCTURAL BUT THE STATEMENT AFTER IT DOES NOT MENTION IT: "
                                    "%s, %s" % (p, k))
            elif used == "no" and status != "unnecessary":
                failures.append("HYPOTHESIS %s OF %s IS UNUSED IN ITS PROOF, SO THE RESULT HOLDS "
                                "WITHOUT IT; RECORDED AS %s" % (k, p, status.upper()))
            elif status == "necessary":
                cx = [t for t in lean_names(ev) if t in info]
                if not cx:
                    failures.append("NECESSARY WITHOUT A COUNTEREXAMPLE: %s, %s" % (p, k))
                elif not any(info[t]["found"] and info[t]["negation"] for t in cx):
                    failures.append("COUNTEREXAMPLE IS NOT A NEGATION: %s, %s: %s" % (p, k, cx))
                else:
                    # The counterexample must refute the result itself with
                    # this hypothesis removed, every other binder kept: a
                    # negation at one model says nothing about whether that
                    # model satisfies the other hypotheses.
                    if not any(idx in dropped.get((p, t), []) for t in cx):
                        other = sorted({binder_key(info[p]["binders"][i])
                                        for t in cx for i in dropped.get((p, t), [])})
                        failures.append("COUNTEREXAMPLE DOES NOT REFUTE %s WITH %s REMOVED: %s%s"
                                        % (p, k, ", ".join(cx),
                                           " (it refutes the result with %s removed)"
                                           % ", ".join(other) if other else ""))
            elif status == "unnecessary" and used != "no":
                proofs = [t for t in lean_names(ev) if t in info and info[t]["found"]]
                if not proofs:
                    failures.append("UNNECESSARY BUT USED, AND NO PROOF WITHOUT IT IS NAMED: %s, %s"
                                    % (p, k))
            elif status == "open" and not ev.strip():
                failures.append("OPEN WITHOUT A REASON: %s, %s" % (p, k))
    for (d, k) in rows:
        if d in args.principal and info[d]["found"]:
            keys = {binder_key(b) for b in info[d]["binders"] if b[2]}
            if k not in keys:
                failures.append("NECESSITY ROW FOR A HYPOTHESIS THE STATEMENT DOES NOT HAVE: %s, %s"
                                % (d, k))

    # 3. definitions in statements
    drows = {d.strip("`"): (ch, anc) for d, ch, anc in defs}
    needed_defs = set()
    for p in args.principal:
        if info[p]["found"]:
            needed_defs.update(info[p]["projectDefs"])
    for d in sorted(needed_defs):
        if d not in drows:
            failures.append("DEFINITION IN A PRINCIPAL STATEMENT WITH NO ROW: %s" % d)
    for d, (ch, anc) in drows.items():
        chars = [t for t in lean_names(ch) if t in info and info[t]["found"]]
        if not chars:
            failures.append("DEFINITION WITH NO CHARACTERISING THEOREM: %s" % d)
        elif not any(d in info[t]["typeConstants"] for t in chars):
            failures.append("NO THEOREM NAMED FOR %s MENTIONS IT IN ITS STATEMENT" % d)
        if not anc.strip() or (anc.strip().startswith("none") and len(anc.strip()) < 8):
            failures.append("DEFINITION WITHOUT AN ANCHOR OR A REASON FOR NONE: %s" % d)

    print("principal results: %d; partial operations needing a guard: %d; hypotheses: %d; "
          "definitions in statements: %d" % (
              len(args.principal), len(need),
              sum(1 for p in args.principal if info[p]["found"]
                  for b in info[p]["binders"] if b[2]),
              len(needed_defs)))
    for p in args.principal:
        if info[p]["found"]:
            unused = [binder_key(b) for b in info[p]["binders"] if b[2] and b[3] == "no"]
            if unused:
                print("  %s: hypotheses unused in the proof: %s" % (p, ", ".join(unused)))
    for f in failures:
        print(f)
    if failures:
        return 1
    print("Every partial operation is guarded, every hypothesis has a status the proof "
          "agrees with, and every definition in a statement is characterised.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
