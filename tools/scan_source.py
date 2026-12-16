#!/usr/bin/env python3
"""
Find every escape hatch in a project's Lean sources and require each to be
recorded, with its reason, in a table.

The environment checks read what the compiler produced. Some constructs change
what it produces, or what a reader of the statements believes they say, and
leave nothing an environment check can see: a `set_option debug.skipKernelTC`
that lets a declaration skip the kernel, an `#exit` that silently ends a file,
a `macro` or `notation` that changes what a statement's symbols mean, an
`@[implemented_by]` that swaps the code `native_decide` runs, an `#eval` that
edits the environment. This scan reads the sources, with comments and string
literals removed, and finds each such token.

No token is forbidden outright: a test driver is made of `#eval` commands, and a
model may declare axioms. Every occurrence must be recorded instead, as a row
of the table between `<!-- escape:begin -->` and `<!-- escape:end -->`:

    | file | token | count | reason |

`file` is relative to the project, `count` is how many times the token occurs
in that file, and `reason` is not empty. A token in a file with no row, a count
that differs from the row, or a row with no occurrence fails. Counts rather than
line numbers, so that editing a file does not invalidate the table unless it
adds or removes an escape hatch.

Usage:
    python3 scan_source.py --project PATH --table FILE.md [--floor N]

    --floor  the least number of Lean files the scan must read (default 1)

Exit status 0 when every occurrence is recorded and every row is found.
"""
import argparse
import os
import re
import sys

# Each token, with what it can do. Word boundaries apply, so `sorryAx`,
# `allowOpaque` and `axiom_usage` do not match `sorry`, `opaque` and `axiom`.
TOKENS = {
    "sorry": "an incomplete proof",
    "admit": "an incomplete proof",
    "native_decide": "a proof by compiled code, trusted through an axiom",
    "+native": "the native option of decide, as native_decide",
    "ofReduceBool": "the axiom behind compiled-code proofs",
    "trustCompiler": "the axiom that trusts the compiler",
    "skipKernelTC": "declarations added without kernel checking",
    "#exit": "the rest of the file is never compiled",
    "addDecl": "a declaration added by a program, which may skip checks",
    "addDeclWithoutChecking": "a declaration added without kernel checking",
    "modifyEnv": "the environment edited by a program",
    "setEnv": "the environment replaced by a program",
    "implemented_by": "compiled code replaced, which native_decide then runs",
    "extern": "compiled code supplied from outside Lean",
    "csimp": "compiled code replaced by a rewrite",
    "unsafe": "a declaration exempt from the kernel's checks",
    "axiom": "an assumption",
    "opaque": "a constant whose value the kernel cannot unfold",
    "#eval": "a program run at compile time",
    "run_cmd": "a program run at compile time",
    "run_elab": "a program run at compile time",
    "run_meta": "a program run at compile time",
    "macro": "new syntax, which can change what a statement says",
    "macro_rules": "new syntax, which can change what a statement says",
    "elab": "a new elaborator, which can change what a statement says",
    "elab_rules": "a new elaborator, which can change what a statement says",
    "syntax": "new syntax, which can change what a statement says",
    "notation": "new notation, which can change what a statement says",
    "infix": "new notation, which can change what a statement says",
    "infixl": "new notation, which can change what a statement says",
    "infixr": "new notation, which can change what a statement says",
    "prefix": "new notation, which can change what a statement says",
    "postfix": "new notation, which can change what a statement says",
    "nolint": "a linter finding suppressed",
}


# Tokens that are names of Lean's own constants or options, written qualified
# (`Lean.addDecl`, `debug.skipKernelTC`): a preceding dot does not hide them.
QUALIFIED = {"ofReduceBool", "trustCompiler", "skipKernelTC", "addDecl",
             "addDeclWithoutChecking", "modifyEnv", "setEnv", "implemented_by",
             "extern", "csimp"}


def pattern_for(token):
    if token.startswith("#") or token.startswith("+"):
        return re.compile(r"(?<![\w#+])" + re.escape(token) + r"(?![\w'])")
    if token in QUALIFIED:
        return re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
    return re.compile(r"(?<![\w.'])" + re.escape(token) + r"(?![\w'])")


def strip(text):
    """Remove comments (nested block comments included) and string and
    character literals, keeping line structure."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        elif c == "'" and i + 2 < n and (text[i + 2] == "'" or
                                         (text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'")):
            # a character literal such as 'a' or '\n'; a prime in a name is not one
            prev = text[i - 1] if i else " "
            if prev.isalnum() or prev in "_'.":
                out.append(c)
                i += 1
            else:
                i += 3 if text[i + 2] == "'" else 4
                out.append("' '")
        else:
            out.append(c)
            i += 1
    if depth:
        raise SystemExit("unterminated block comment")
    return "".join(out)


def read_table(path):
    text = open(path, encoding="utf-8").read()
    b, e = "<!-- escape:begin -->", "<!-- escape:end -->"
    if text.count(b) != 1 or text.count(e) != 1:
        raise SystemExit("%s: expected one %s and one %s" % (path, b, e))
    rows = {}
    for line in text[text.index(b) + len(b):text.index(e)].splitlines():
        line = line.strip()
        if not line.startswith("|") or set(line) <= set("|-: "):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if cells[0].lower() == "file":
            continue
        if len(cells) != 4:
            raise SystemExit("%s: a row needs four cells: %s" % (path, line))
        f, tok, count, reason = cells
        f, tok = f.strip("`"), tok.strip("`")
        if tok not in TOKENS:
            raise SystemExit("%s: unknown token %r" % (path, tok))
        if not count.isdigit():
            raise SystemExit("%s: count is not a number: %s" % (path, line))
        if not reason:
            raise SystemExit("%s: a row has no reason: %s" % (path, line))
        if (f, tok) in rows:
            raise SystemExit("%s: duplicate row for %s %s" % (path, f, tok))
        rows[(f, tok)] = int(count)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", required=True)
    ap.add_argument("--table", required=True)
    ap.add_argument("--floor", type=int, default=1)
    args = ap.parse_args()

    pats = {t: pattern_for(t) for t in TOKENS}
    found = {}
    files = 0
    for dirpath, dirnames, names in os.walk(args.project):
        dirnames[:] = [d for d in dirnames if d not in {".lake", "build", ".git"}]
        for name in sorted(names):
            if not name.endswith(".lean"):
                continue
            files += 1
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, args.project)
            body = strip(open(path, encoding="utf-8").read())
            for tok, pat in pats.items():
                k = len(pat.findall(body))
                if k:
                    found[(rel, tok)] = k
    print("Lean files read: %d (floor %d)" % (files, args.floor))
    if files < args.floor:
        raise SystemExit("SCAN READ %d FILES; expected at least %d" % (files, args.floor))

    rows = read_table(args.table)
    failures = 0
    for key in sorted(found):
        if key not in rows:
            failures += 1
            print("UNRECORDED ESCAPE HATCH: %s uses `%s` %d time(s): %s"
                  % (key[0], key[1], found[key], TOKENS[key[1]]))
        elif rows[key] != found[key]:
            failures += 1
            print("COUNT CHANGED: %s uses `%s` %d time(s); the table records %d"
                  % (key[0], key[1], found[key], rows[key]))
    for key in sorted(rows):
        if key not in found:
            failures += 1
            print("RECORDED BUT ABSENT: %s, `%s`" % key)
    print("escape hatches found: %d kinds in %d files; rows: %d"
          % (len(found), len({k[0] for k in found}), len(rows)))
    if failures:
        return 1
    print("Every escape hatch in the sources is recorded with its reason.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
