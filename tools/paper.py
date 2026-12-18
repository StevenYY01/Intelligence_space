#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
paper.py
Locate the paper of record, and check that its version is stated consistently.

Every tool that reads the paper used to name the file. Three of them named
`intelligence_space_v4_71.docx` in a hardcoded path, and the historical failure
this repository's audit apparatus was built after was a paper filename that
changed while a reader's path did not. A version that is correct today is the
same defect as one that is wrong today, one revision later, so the version is
removed from the readers and derived here instead.

Run as a script, this is also the check. Three things are asserted, and each
has drifted at least once:

**Exactly one paper.** Two `.docx` files under `paper/` and a reader that globs
would pick one of them silently.

**The version in the document's header equals the version in its filename.**
The arXiv export of v4.72 carried `v4.71` in its running head; nothing looked.

**A tagged commit's tag equals the paper's version.** The comparison is made
only when `paper/` is as committed: a tag describes its commit, and a new
paper checked before it is committed on top of a tagged release is not the
paper the tag describes. Tags `v4.72` and `v4.73`
were placed on commits whose paper file was still named `v4_71`, and whose
contents by then included the equation-level audit, the corrected axiom
disclosure and the note on Theorem 4. The name described less than the content
for thirteen commits. An untagged commit is work in progress and asserts
nothing; the tag is the point at which the claim is made, so the tag is where
this is enforced.

Usage:
    python3 tools/paper.py            # run the check
    from paper import paper_path      # or paper_version
Exit:
    0 if all three hold, 1 otherwise.
"""

import glob
import os
import re
import subprocess
import sys
import zipfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PATTERN = os.path.join(REPO, "paper", "intelligence_space_v4_*.docx")


def paper_path():
    """The one paper in `paper/`. Two, or none, is an error and not a choice."""
    found = sorted(glob.glob(PATTERN))
    if len(found) != 1:
        raise SystemExit(
            "expected exactly one paper matching %s, found %d%s"
            % (os.path.relpath(PATTERN, REPO), len(found),
               ": " + ", ".join(os.path.basename(f) for f in found)
               if found else ""))
    return found[0]


def paper_version():
    """The version the filename claims, in the dotted form the tags use."""
    name = os.path.basename(paper_path())
    m = re.search(r"_v(\d+)_(\d+)\.docx$", name)
    if not m:
        raise SystemExit("cannot read a version from %s" % name)
    return "v%s.%s" % (m.group(1), m.group(2))


def main():
    path = paper_path()
    version = paper_version()
    print("paper   : %s" % os.path.relpath(path, REPO))
    print("version : %s" % version)

    failures = 0

    with zipfile.ZipFile(path) as z:
        heads = [n for n in z.namelist()
                 if re.fullmatch(r"word/header\d*\.xml", n)]
        if not heads:
            failures += 1
            print("\nNO HEADER: the running head carries the version number, "
                  "and there is none.")
        stated = set()
        for n in heads:
            stated |= set(re.findall(r"v\d+\.\d+", z.read(n).decode("utf-8")))
    print("header  : %s" % (", ".join(sorted(stated)) or "no version found"))
    if stated != {version}:
        failures += 1
        print("\nHEADER DISAGREES WITH THE FILENAME")
        print("  filename says %s, header says %s"
              % (version, ", ".join(sorted(stated)) or "nothing"))
        print("  The running head is what a reader of a printed copy sees.")

    tags = subprocess.run(["git", "tag", "--points-at", "HEAD"], cwd=REPO,
                          capture_output=True, text=True).stdout.split()
    # A tag describes the commit it points at. When paper/ differs from HEAD,
    # the paper being checked is not the one the tag describes, and comparing
    # them reports a disagreement between two different papers. That happened
    # at v4.76 and again at v4.8, each time a new version was checked before it
    # was committed on top of the previous release.
    dirty = subprocess.run(["git", "status", "--porcelain", "--untracked-files=all",
                            "--", "paper"], cwd=REPO,
                           capture_output=True, text=True).stdout.strip()
    if tags and dirty:
        print("tag     : HEAD is tagged %s, but paper/ differs from HEAD, so the "
              "tag describes\n          the committed paper and nothing is "
              "claimed yet about this one" % ", ".join(tags))
    elif not tags:
        print("tag     : HEAD is untagged, so nothing is claimed about the "
              "version yet")
    else:
        print("tag     : %s" % ", ".join(tags))
        if version not in tags:
            failures += 1
            print("\nTAG DISAGREES WITH THE PAPER")
            print("  HEAD is tagged %s and the paper is %s."
                  % (", ".join(tags), version))
            print("  A tag is a claim that the tree is that version. Either "
                  "the paper is stale or the tag is.")

    print()
    if failures:
        print("%d disagreement(s)." % failures)
        return 1
    print("The paper's version is stated the same way in every place that "
          "states it.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
