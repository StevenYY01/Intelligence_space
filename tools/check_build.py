#!/usr/bin/env python3
"""
Check that the development builds, and that the build is the whole development.

Two properties a passing `lake build` does not establish on its own:

  A floor on the compilation-unit count. A root module that loses its imports
  builds successfully while compiling almost nothing, and every declaration
  silently disappears. That happened once and reached main.

  Import completeness. Every module under `formal/IST/` is imported by the root
  module `formal/IST.lean`, checked by counting.

A third property a passing `lake test` does not establish:

  Import tracking. Every module of the development that a file of it imports
  is one Lake can build, by Lake's own rule (LeanLibConfig.isBuildableModule).
  Lake does not track an import it cannot build: the importing module compiles
  against whatever artifact is on the search path and is not rebuilt when that
  source changes, so `lake test` would check a stale build. A glob `IST.+` on
  the main library would do this, since it selects the submodules of IST and
  not the root module the test library imports.

These two checks ran as inline shell in continuous integration, where nothing
could show that they fail when their property is false. They live here so that
the integration step and the negative control in
`audit/tools/negative_controls.py` run the same code.

Usage:
    python3 tools/check_build.py
"""
import os
import re
import subprocess
import sys
import tomllib

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.join(REPO, "formal")

# The development compiles to about 2,670 units against the pinned Mathlib.
# The floor is set well below that and well above what a root module with no
# imports compiles.
JOB_FLOOR = 2000


def build_job_count():
    r = subprocess.run(["lake", "build"], cwd=FORMAL, capture_output=True, text=True)
    log = r.stdout + r.stderr
    if r.returncode != 0:
        sys.stdout.write(log[-4000:])
        raise SystemExit("lake build failed with exit status %d" % r.returncode)
    found = re.findall(r"Build completed successfully \((\d+) jobs?\)", log)
    if not found:
        sys.stdout.write(log[-4000:])
        raise SystemExit("lake build reported no job count")
    return int(found[-1])


def module_counts():
    on_disk = 0
    for dirpath, _, names in os.walk(os.path.join(FORMAL, "IST")):
        on_disk += sum(1 for n in names if n.endswith(".lean"))
    root = open(os.path.join(FORMAL, "IST.lean"), encoding="utf-8").read()
    imported = len(re.findall(r"^import IST\.", root, re.M))
    return on_disk, imported


def untracked_imports():
    """Pairs (file, module) where a file of the development imports a module of
    it that no lean_lib in formal/lakefile.toml can build. Lake's rule: a glob
    matches the module, or a root is a prefix of it and a glob matches that
    root. `X.+` matches X's submodules only, `X.*` matches X and its
    submodules, any other glob one name; globs default to the roots, and roots
    to the library name."""
    with open(os.path.join(FORMAL, "lakefile.toml"), "rb") as f:
        libs = tomllib.load(f).get("lean_lib", [])
    if not libs:
        raise SystemExit("formal/lakefile.toml declares no lean_lib")

    def matches(glob, mod):
        if glob.endswith(".+"):
            return mod.startswith(glob[:-2] + ".")
        if glob.endswith(".*"):
            return mod == glob[:-2] or mod.startswith(glob[:-2] + ".")
        return mod == glob

    def buildable(mod):
        for lib in libs:
            roots = lib.get("roots", [lib["name"]])
            globs = lib.get("globs", roots)
            if any(matches(g, mod) for g in globs):
                return True
            if any((mod == r or mod.startswith(r + ".")) and any(matches(g, r) for g in globs)
                   for r in roots):
                return True
        return False

    found = []
    for dirpath, dirnames, names in os.walk(FORMAL):
        dirnames[:] = [d for d in dirnames if d not in {".lake", "build", ".git"}]
        for n in sorted(names):
            if not n.endswith(".lean") or n.startswith("lakefile"):
                continue
            src = os.path.join(dirpath, n)
            text = open(src, encoding="utf-8").read()
            for mod in re.findall(r"^import\s+([A-Za-z0-9_.']+)\s*$", text, re.M):
                local = os.path.join(FORMAL, *mod.split(".")) + ".lean"
                if os.path.isfile(local) and not buildable(mod):
                    found.append((os.path.relpath(src, FORMAL), mod))
    return found


def main():
    failures = 0

    jobs = build_job_count()
    print("build jobs: %d (floor %d)" % (jobs, JOB_FLOOR))
    if jobs < JOB_FLOOR:
        failures += 1
        print("BUILD REPORTED %d JOBS; expected at least %d." % (jobs, JOB_FLOOR))
        print("The root module has probably lost imports. Check formal/IST.lean.")

    on_disk, imported = module_counts()
    print("modules on disk: %d, imported by IST.lean: %d" % (on_disk, imported))
    if imported < on_disk:
        failures += 1
        print("IST.lean imports %d of %d modules." % (imported, on_disk))

    untracked = untracked_imports()
    print("local imports Lake cannot build: %d" % len(untracked))
    if untracked:
        failures += 1
        print("UNTRACKED IMPORT: Lake will not rebuild these modules when their")
        print("source changes, so the importing files check a stale build:")
        for src, mod in untracked:
            print("    %s imports %s" % (src, mod))

    if failures:
        return 1
    print("The build is complete, the root module imports every module, and")
    print("every local import is one Lake builds and tracks.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
