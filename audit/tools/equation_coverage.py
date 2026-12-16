#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
equation_coverage.py
One row per displayed equation, checked against the paper and the development.

`EQUATION_AUDIT.md` reported ninety-two numbered equations, fifty checked and
none unchecked, while naming only thirty-nine of them; the rest were covered by
sentences about groups. The count was also wrong, because the extractor took a
row of the notation table for a displayed equation. A count that is asserted
rather than itemised cannot be checked, so the record is now a table, between
the markers `<!-- coverage:begin -->` and `<!-- coverage:end -->`, with one row
per displayed equation:

    | (label) | where | class | declarations | evidence |

and this script checks it in both directions.

**Against the paper.** Every displayed equation has exactly one row and every
row names a displayed equation. A display whose mathematics is empty, or is only
an end-of-proof mark, numbers nothing: equation (F.1) of v4.74 was such a
display, and the bound its proof establishes stood in the sentence above it.

**Against its own classes.**

    axiom           an axiom, or a field the development assumes
    definition      introduces an object
    machine-checked a declaration whose elaborated statement is the equation
    numerical       recomputed by verification/audit_arithmetic.py
    read            checked by reading, in a pass this document records

A machine-checked row names at least one declaration. An axiom or definition
row names the declaration that encodes it, or says `not encoded:` and why. A
numerical row names, in backquotes, the labels of the checks of
`audit_arithmetic.py` that recompute it, and every one must be printed as `OK`
when that script runs. A read row begins with the name of a pass of this
document that is one of its headings.

**Against the development.** Every declaration a row names resolves in the
compiled environment. And every equation number the Lean sources cite points
back to a row that names the citing code: an equation cited in a declaration's
docstring must be listed against that declaration, and one cited anywhere else
in a module must be listed against some declaration of that module (in the root
module, which only indexes the others, against the module its bullet names). In
v4.75 the Lean documentation still carried the equation numbers of v4.7, under
which "Eq (9)" named Axiom III.1 in one module and Axiom II.5 in another; every
such label exists in the paper, so a check of existence alone passed them.

Usage:
    python3 audit/tools/equation_coverage.py [--paper PATH] [--audit PATH]
Exit:
    0 if every check holds, 1 otherwise.
"""

import argparse
import os
import re
import subprocess
import sys
from collections import Counter

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "tools"))

from paper import paper_path                                  # noqa: E402
from checkrefs import display_equation_tags, references       # noqa: E402
from checkdecls import query_environment                      # noqa: E402

FORMAL = os.path.join(REPO, "formal")
CLASSES = ("axiom", "definition", "machine-checked", "numerical", "read")
PROOF_MARKS = {"", "▫", "□", "∎"}
BEGIN, END = "<!-- coverage:begin -->", "<!-- coverage:end -->"


def table_rows(audit_path):
    """Rows of the coverage table, as dicts. Raises when the markers are
    missing or the table yields too few rows to have been read."""
    text = open(audit_path, encoding="utf-8").read()
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit("%s: expected one %s and one %s" % (audit_path, BEGIN, END))
    block = text[text.index(BEGIN) + len(BEGIN):text.index(END)]
    rows = []
    for line in block.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 5 or not re.fullmatch(r"\(([^()]+)\)", cells[0]):
            continue
        decls = re.findall(r"`([^`]+)`", cells[3])
        rows.append({"label": cells[0][1:-1], "where": cells[1], "class": cells[2],
                     "decls": decls, "evidence": cells[4], "line": line.strip()})
    if len(rows) < 50:
        raise SystemExit("the coverage table yielded %d rows; it was not read" % len(rows))
    return rows, text


def pass_names(audit_text):
    """The names of this document's passes, from its headings."""
    return set(re.findall(r"^## ([A-Z][a-z]+ pass)\b", audit_text, re.M))


def arithmetic_ok_labels():
    """Labels the arithmetic script prints as passed. The script is run, not
    read, so a label whose check fails, or no longer exists, is not counted."""
    script = os.path.join(REPO, "verification", "audit_arithmetic.py")
    r = subprocess.run([sys.executable, script], cwd=REPO, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit("audit_arithmetic.py failed:\n" + r.stdout + r.stderr)
    # The script prints "%s %-14s %s" with a four-character status, so a label
    # occupies the fourteen columns after "OK   ".
    labels = {line[5:19].strip() for line in r.stdout.splitlines()
              if line.startswith("OK   ")}
    if len(labels) < 10:
        raise SystemExit("audit_arithmetic.py reported %d passing checks; its output"
                         " was not read" % len(labels))
    return labels


def module_of_file(path):
    rel = os.path.relpath(path, FORMAL)
    return rel[:-5].replace(os.sep, ".")


def lean_source_citations():
    """(module, label, line) for every equation citation in a Lean source of
    the development. In the root module, which indexes the others, a citation
    belongs to the module named by the bullet it sits in."""
    out = []
    files = [os.path.join(FORMAL, "IST.lean")]
    for root, dirs, names in os.walk(os.path.join(FORMAL, "IST")):
        dirs[:] = [d for d in dirs if d not in {".lake", "build"}]
        files += [os.path.join(root, n) for n in sorted(names) if n.endswith(".lean")]
    for path in files:
        text = open(path, encoding="utf-8").read()
        module = module_of_file(path)
        bullets = None
        if module == "IST":
            # Start of each bullet "  - `Name.lean` ..." and the module it names.
            bullets = [(m.start(), "IST." + m.group(1)[:-5].replace("/", "."))
                       for m in re.finditer(r"^\s*- `([A-Za-z0-9_/]+\.lean)`", text, re.M)]
        for kind, label, _, pos in references(text):
            if kind != "equation":
                continue
            line = text.count("\n", 0, pos) + 1
            owner = module
            if bullets is not None:
                prior = [b for b in bullets if b[0] <= pos]
                # The citation must lie in the bullet: no blank line between.
                if not prior or "\n\n" in text[prior[-1][0]:pos]:
                    owner = None
                else:
                    owner = prior[-1][1]
            out.append((owner, label, "%s:%d" % (os.path.relpath(path, REPO), line)))
    if len(out) < 50:
        raise SystemExit("the Lean sources yielded %d equation citations; they were"
                         " not read" % len(out))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper", default=None)
    ap.add_argument("--audit", default=os.path.join(REPO, "audit", "EQUATION_AUDIT.md"))
    args = ap.parse_args()
    paper = args.paper or paper_path()

    displays = display_equation_tags(paper, with_math=True)
    paper_labels = [t for t, _ in displays]
    rows, audit_text = table_rows(args.audit)
    passes = pass_names(audit_text)
    problems = []

    # The paper.
    for tag, math in displays:
        if math.strip() in PROOF_MARKS:
            problems.append("(%s) NUMBERS NO EQUATION: its display holds %r" % (tag, math.strip()))
    counts = Counter(r["label"] for r in rows)
    for label, n in sorted(counts.items()):
        if n > 1:
            problems.append("(%s) DUPLICATE ROW: %d rows" % (label, n))
    for label in paper_labels:
        if label not in counts:
            problems.append("(%s) NO ROW for a displayed equation of the paper" % label)
    for label in counts:
        if label not in paper_labels:
            problems.append("(%s) ROW FOR NO EQUATION: the paper displays no such number" % label)

    # The classes.
    ok_labels = None
    for r in rows:
        where = "(%s)" % r["label"]
        if r["class"] not in CLASSES:
            problems.append("%s UNKNOWN CLASS %r" % (where, r["class"]))
            continue
        if r["class"] == "machine-checked" and not r["decls"]:
            problems.append("%s MACHINE-CHECKED WITH NO DECLARATION" % where)
        if r["class"] in ("axiom", "definition") and not r["decls"] \
                and not r["evidence"].startswith("not encoded:"):
            problems.append("%s %s WITH NO DECLARATION and no `not encoded:` reason"
                            % (where, r["class"].upper()))
        if r["class"] == "numerical":
            if ok_labels is None:
                ok_labels = arithmetic_ok_labels()
            named = re.findall(r"`(\([^`]*)`", r["evidence"])
            if not named:
                problems.append("%s NUMERICAL WITH NO CHECK LABEL" % where)
            for lab in named:
                if lab not in ok_labels:
                    problems.append("%s NUMERICAL CHECK %r IS NOT REPORTED AS PASSED"
                                    % (where, lab))
        if r["class"] == "read":
            m = re.match(r"([A-Z][a-z]+ pass)\b", r["evidence"])
            if not m or m.group(1) not in passes:
                problems.append("%s READ WITHOUT A PASS OF THIS DOCUMENT: %r"
                                % (where, r["evidence"][:40]))

    # The development.
    listed = sorted({d for r in rows for d in r["decls"]})
    found, docs = query_environment(set(listed))
    modules = query_environment.modules
    for r in rows:
        for d in r["decls"]:
            if not found[d]:
                problems.append("(%s) DECLARATION DOES NOT RESOLVE: %s" % (r["label"], d))
    by_label = {r["label"]: set(r["decls"]) for r in rows}
    doc_citations = 0
    for name, (module, doc) in sorted(docs.items()):
        for kind, label, _, _ in references(doc):
            if kind != "equation":
                continue
            doc_citations += 1
            if label not in by_label:
                problems.append("%s CITES (%s), WHICH HAS NO ROW" % (name, label))
            elif name not in by_label[label]:
                problems.append("%s CITES (%s) IN ITS DOCSTRING BUT THE ROW DOES NOT LIST IT"
                                % (name, label))
    source = lean_source_citations()
    for owner, label, where in source:
        if owner is None:
            problems.append("%s CITES (%s) OUTSIDE ANY BULLET OF THE ROOT MODULE" % (where, label))
        elif label not in by_label:
            problems.append("%s CITES (%s), WHICH HAS NO ROW" % (where, label))
        elif not any(modules.get(d) == owner for d in by_label[label]):
            problems.append("%s CITES (%s) BUT ITS ROW LISTS NO DECLARATION OF %s"
                            % (where, label, owner))

    by_class = Counter(r["class"] for r in rows)
    print("displayed equations in the paper : %d" % len(paper_labels))
    print("rows in the coverage table       : %d" % len(rows))
    for c in CLASSES:
        print("  %-16s %d" % (c, by_class.get(c, 0)))
    print("declarations named               : %d" % len(listed))
    print("docstring citations of equations : %d" % doc_citations)
    print("source citations of equations    : %d" % len(source))
    if problems:
        print("\nEQUATION COVERAGE FAILS (%d):" % len(problems))
        for p in problems:
            print("  " + p)
        return 1
    print("\nEvery displayed equation has one row, every row its evidence, and every")
    print("equation the Lean sources cite is listed against the code that cites it.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
