#!/usr/bin/env python3
"""
Replay every declaration of a project through the Lean kernel, one module at a
time, with the `leanchecker` that ships with the toolchain.

Why this is needed. Every other check reads the environment the elaborator
built. A declaration added without kernel checking, for example under
`set_option debug.skipKernelTC true` by a command that calls `addDecl`, enters
that environment unchecked: a proof of `False` whose value is `True.intro`
compiles, `#print axioms` reports no axioms, it contains no `sorry`, and every
environment check, footprint pin and linter passes. `leanchecker` reloads each
module's compiled declarations into the environment of its imports and checks
each one with the kernel, so such a declaration fails with a kernel error.

One module at a time. `leanchecker` replays every module matching its target in
parallel, each in its own copy of the imported environment; with Mathlib
imported, forty-eight modules at once exhausted seven gigabytes. This script
runs one `leanchecker` per module, so memory stays at one copy.

Usage:
    python3 replay_kernel.py --project PATH --root ROOT [--root ROOT2 ...]
                             --floor N

    --project  the directory holding the lakefile; the modules must be built
    --root     a module root whose modules are replayed, e.g. MyProject; the
               source tree is ROOT.lean and ROOT/
    --floor    the least number of modules that must be replayed; an empty or
               mistyped root cannot pass with zero

A root module that holds only imports is skipped and named: `leanchecker` has
no exact mode, and giving it the root would replay every module at once. A root
module with declarations of its own is an error, for the same reason.

Exit status 0 when every module replays, 1 when any fails.
"""
import argparse
import os
import re
import subprocess
import sys
import time

DECLARATION = re.compile(
    r"^\s*(@\[[^\]]*\]\s*)*((private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|axiom|opaque|structure|class|inductive|example)\b",
    re.M)


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def modules_of(project, root):
    base = os.path.join(project, *root.split("."))
    root_file = base + ".lean"
    if not os.path.isdir(base) and not os.path.isfile(root_file):
        raise SystemExit("no module %s under %s" % (root, project))
    mods = []
    if os.path.isdir(base):
        for dirpath, dirnames, names in os.walk(base):
            dirnames[:] = [d for d in dirnames if d not in {".lake", "build"}]
            for n in sorted(names):
                if n.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dirpath, n), project)
                    mods.append(rel[:-len(".lean")].replace(os.sep, "."))
    has_children = bool(mods)
    if os.path.isfile(root_file):
        body = strip_comments(open(root_file, encoding="utf-8").read())
        if has_children:
            if DECLARATION.search(body):
                raise SystemExit(
                    "%s has submodules and declarations of its own; leanchecker has no "
                    "exact mode, so it cannot be replayed alone" % root)
            print("skipped %s: it holds only imports" % root)
        else:
            mods.append(root)
    for m in mods:
        sub = os.path.join(project, *m.split(".")) + ".lean"
        if os.path.isdir(os.path.join(project, *m.split("."))) and m != root:
            body = strip_comments(open(sub, encoding="utf-8").read())
            if DECLARATION.search(body):
                raise SystemExit(
                    "%s has submodules and declarations of its own; leanchecker has no "
                    "exact mode, so it cannot be replayed alone" % m)
    return sorted(set(mods))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", required=True)
    ap.add_argument("--root", action="append", required=True)
    ap.add_argument("--floor", type=int, required=True)
    args = ap.parse_args()

    modules = []
    for r in args.root:
        modules.extend(modules_of(args.project, r))
    # A module that has submodules is replayed through its children; replaying
    # it by name would replay them all at once.
    leaves = [m for m in modules
              if not os.path.isdir(os.path.join(args.project, *m.split(".")))]
    print("modules to replay: %d (floor %d)" % (len(leaves), args.floor))
    if len(leaves) < args.floor:
        raise SystemExit("REPLAY SEES %d MODULES; expected at least %d" % (len(leaves), args.floor))

    failures = []
    t0 = time.time()
    for m in leaves:
        r = subprocess.run(["lake", "env", "leanchecker", m], cwd=args.project,
                           capture_output=True, text=True)
        if r.returncode != 0:
            failures.append(m)
            print("KERNEL REPLAY FAILED: %s" % m)
            sys.stdout.write((r.stdout + r.stderr)[-3000:])
            print()
    print("replayed %d modules in %.0f s" % (len(leaves), time.time() - t0))
    if failures:
        print("%d MODULE(S) FAIL KERNEL REPLAY: %s" % (len(failures), ", ".join(failures)))
        return 1
    print("Every declaration of every module passes the kernel.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
