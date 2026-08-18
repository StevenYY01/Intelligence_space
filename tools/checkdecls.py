#!/usr/bin/env python3
"""
Check that every Lean declaration named in the project's documentation actually
exists in the development.

The failure this guards against recurred throughout the v4.6 revision: a
document naming a declaration that has since been renamed or removed, so that a
reader following the correspondence finds nothing. Run it in CI.

    python3 tools/checkdecls.py
"""
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.join(REPO, "formal")

DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)")
END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_'.]+)")

# Names that appear in prose or are produced by the elaborator rather than
# written in the source. Mentioning a module is not a claim that a declaration
# of that name exists.
IGNORE = {
    "IST.lean", "IST.Consistency", "IST.NonTriviality", "IST.NonTrivial",
    "IST.Independence", "IST.Detect", "IST.Separation", "IST.Explosion",
    "IST.Gauge", "IST.Driven", "IST.CMO", "IST.Divergence",
    "IST.ConcreteModels", "IST.Cascade",
    "IST.ConcreteModels.instHasDimensionGenerationMultiDimState",
}


def collect_declarations():
    names = set()
    for root, dirs, files in os.walk(os.path.join(FORMAL, "IST")):
        dirs[:] = [d for d in dirs if d not in {".lake", "build"}]
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            stack = []
            for line in open(os.path.join(root, f), encoding="utf-8"):
                m = NAMESPACE_RE.match(line)
                if m:
                    stack.append(m.group(1))
                    continue
                m = END_RE.match(line)
                if m and stack and stack[-1] == m.group(1):
                    stack.pop()
                    continue
                m = DECL_RE.match(line)
                if m:
                    short = m.group(2)
                    names.add(short)
                    if stack:
                        names.add(".".join(stack) + "." + short)
    return names


def docx_text(path):
    """Plain text of a .docx, for scanning Appendix H. The paper is the only
    document most readers will see, so its correspondence table is the one that
    matters most."""
    import zipfile
    # Do not swallow failures here. A silently empty result drops the paper
    # from the scan while every other line of output still reads normally,
    # which is worse than no check at all: it was exactly this that let the
    # correspondence appendix fall out of scope during a rename.
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    return " ".join(re.findall(r"<w:t[^>]*>(.*?)</w:t>", xml, re.S))


def cited_names():
    cited = {}
    targets = [
        os.path.join(FORMAL, "README.md"),
        os.path.join(REPO, "README.md"),
        os.path.join(FORMAL, "AxiomReport.lean"),
        os.path.join(REPO, "paper", "intelligence_space_v4_71.docx"),
    ]
    # An identifier may not end in a dot or a quote: in AxiomReport the name is
    # wrapped in single quotes by the compiler's own output format.
    pat = re.compile(r"\bIST\.[A-Za-z_][A-Za-z0-9_.]*[A-Za-z0-9_]")
    for path in targets:
        if not os.path.exists(path):
            continue
        text = (docx_text(path) if path.endswith(".docx")
                else open(path, encoding="utf-8").read())
        for m in pat.finditer(text):
            name = m.group(0)
            if name in IGNORE:
                continue
            cited.setdefault(name, set()).add(os.path.relpath(path, REPO))
    return cited



def check_tag_currency():
    """Warn when the latest tag is behind the current commit.

    Every other check here inspects the working tree. What is handed to a
    reviewer is an archive of a tag. Those are different objects, and they
    diverged once: a tag was cut before the scalar reduction, the dependency
    audit and the signature report were written, so an archive of it would
    have been missing the work the paper's Appendix H describes. Nothing
    failed, because nothing was looking.
    """
    import subprocess

    def git(*args):
        try:
            return subprocess.run(["git"] + list(args), cwd=REPO,
                                  capture_output=True, text=True,
                                  check=True).stdout.strip()
        except Exception:
            return None

    head = git("rev-parse", "HEAD")
    if head is None:
        return []
    latest = git("describe", "--tags", "--abbrev=0")
    if not latest:
        return ["no tag exists; an archive for review would have no version to cut from"]
    if git("rev-list", "-n", "1", latest) == head:
        return []
    behind = git("rev-list", "--count", "%s..HEAD" % latest)
    return ["the latest tag %s is %s commit(s) behind HEAD; an archive cut from "
            "it would not contain the current development" % (latest, behind)]


def main():
    decls = collect_declarations()
    cited = cited_names()
    missing = {}
    for name, where in sorted(cited.items()):
        if name in decls:
            continue
        if name.split(".")[-1] in decls:
            continue
        missing[name] = where

    # A sudden drop in the number of cited names means a document stopped
    # being read, not that the documentation shrank.
    FLOOR = 70
    if len(cited) < FLOOR:
        print("IST.* names cited in documents   : %d" % len(cited))
        print("\nTOO FEW CITED NAMES (expected at least %d)." % FLOOR)
        print("A source document is probably not being read. Check that every")
        print("path in `targets` exists and that the paper filename is current.")
        return 1

    print("declarations found in formal/IST : %d" % len(decls))
    print("IST.* names cited in documents   : %d" % len(cited))
    if missing:
        print("\nCITED BUT NOT FOUND (%d):" % len(missing))
        for name, where in sorted(missing.items()):
            print("  %-58s cited in %s" % (name, ", ".join(sorted(where))))
        print("\nEach is a document naming a declaration that does not exist:")
        print("either it was renamed or removed without updating the document,")
        print("or the name is a typo.")
        return 1

    tag_notes = check_tag_currency()
    if tag_notes:
        print("\nTAG CURRENCY:")
        for n in tag_notes:
            print("   ", n)

    print("\nAll cited declarations exist.")

    # Existence is not enough. The paper's Appendix H and the formal README
    # both claim to record the correspondence, and a name present in one but
    # absent from the other is a documentation gap that existence checking
    # cannot see. The README is expected to be finer-grained, listing auxiliary
    # lemmas the paper does not number, so only the other direction is an error.
    docx = {n for n, w in cited.items() if any(x.endswith(".docx") for x in w)}
    readme = {n for n, w in cited.items() if any("README" in x for x in w)}
    only_paper = sorted(docx - readme)
    only_readme = sorted(readme - docx)

    if only_readme:
        print("\nIn a README but not in Appendix H (%d, expected: auxiliary"
              % len(only_readme))
        print("lemmas the paper does not number separately):")
        for n in only_readme:
            print("   ", n)

    if only_paper:
        print("\nIN THE PAPER BUT NOT IN THE FORMAL README (%d):" % len(only_paper))
        for n in only_paper:
            print("   ", n)
        print("\nThe paper cites these and the formal README does not list")
        print("them. Add them to the correspondence table.")
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
