#!/usr/bin/env python3
"""
Check that every Lean declaration named in the project's documentation actually
exists in the development, and that the development says the same about it.

The failure this guards against recurred throughout the v4.6 revision: a
document naming a declaration that has since been renamed or removed, so that a
reader following the correspondence finds nothing. Run it in CI.

Since v4.75 a name is resolved by Lean, in the compiled environment, and must
match exactly. The earlier version searched the source with a pattern and
accepted a name whose last component existed anywhere, so `IST.prop_B0` passed
because `IST.Divergence.prop_B0` existed: a wrong namespace in the paper was
invisible. Three further checks read the same environment:

  every result Table H.1 cites has its axiom footprint pinned in
  `AxiomReport.lean` and its elaborated statement pinned in
  `SignatureReport.lean`. A footprint pin cannot see an assumption carried by an
  instance argument; Axiom III.3a was carried that way, inside the axiom class,
  and no pin covered the results that used it;

  the docstring of each declaration Table H.1 lists against a numbered theorem,
  proposition, corollary or lemma does not name a different statement of the
  same kind while omitting the one the table names. The Lean documentation of
  Theorems 3 and 4 still called them Theorem 2 and Theorem 3 after the paper
  had renumbered them.

    python3 tools/checkdecls.py
"""
import json
import os
import re
import subprocess
import sys
import tempfile

from paper import paper_path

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
    # Runs are joined within a paragraph, where Word may split a name across
    # runs; paragraphs, table cells among them, are kept apart.
    paras = re.findall(r"<w:p\b.*?</w:p>", xml, re.S)
    return "\n".join("".join(re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", p, re.S))
                     for p in paras)


def lean_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def query_environment(names):
    """Ask the compiled environment two things, in one Lean run: whether each
    of `names` is a declaration, and the docstring of every declaration whose
    module belongs to the development (the root module `IST` and every module
    under it). The answer is written by Lean to a JSON file, so nothing depends
    on how the compiler formats its messages.

    Returns (found, docs): `found` maps each queried name to a boolean, `docs`
    maps a declaration name to (module, docstring). The module of each queried
    name that resolves is available as `query_environment.modules`."""
    out_fd, out_path = tempfile.mkstemp(suffix=".json", prefix="checkdecls_env_")
    os.close(out_fd)
    body = ",\n    ".join(lean_string(n) for n in sorted(names))
    src = """import IST
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names : List String := [
    %s]
  let mut out : Array Json := #[]
  for s in names do
    let modName := match env.getModuleIdxFor? s.toName with
      | some idx => (env.header.moduleNames[idx.toNat]!).toString
      | none => ""
    out := out.push (Json.mkObj [("kind", "resolve"), ("name", toJson s),
      ("found", toJson (env.contains s.toName)), ("module", toJson modName)])
  let mods := env.header.moduleNames
  for idx in [0:mods.size] do
    let m := mods[idx]!
    if (`IST).isPrefixOf m then
      for n in env.header.moduleData[idx]!.constNames do
        if let some d ← findDocString? env n then
          out := out.push (Json.mkObj [("kind", "doc"), ("name", toJson n.toString),
            ("module", toJson m.toString), ("doc", toJson d)])
  IO.FS.writeFile %s (Json.arr out).compress
""" % (body, lean_string(out_path))
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="checkdecls_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(src)
    try:
        r = subprocess.run(["lake", "env", "lean", path], cwd=FORMAL,
                           capture_output=True, text=True)
    finally:
        os.remove(path)
    if r.returncode != 0:
        os.remove(out_path)
        raise SystemExit("the environment query failed:\n" + r.stdout + r.stderr)
    data = json.load(open(out_path, encoding="utf-8"))
    os.remove(out_path)
    found = {d["name"]: d["found"] for d in data if d["kind"] == "resolve"}
    query_environment.modules = {d["name"]: d["module"] for d in data
                                 if d["kind"] == "resolve" and d["found"]}
    docs = {d["name"]: (d["module"], d["doc"]) for d in data if d["kind"] == "doc"}
    if set(found) != set(names):
        raise SystemExit("the environment query answered for %d names, %d were asked"
                         % (len(found), len(names)))
    # A development with no documented declaration means the query read nothing.
    if len(docs) < 100:
        raise SystemExit("the environment query returned %d docstrings; expected"
                         " several hundred" % len(docs))
    return found, docs


def table_h1_rows(path):
    """(result, declaration) for every row of Table H.1 whose second cell is a
    single declaration name. The table is the one whose header row opens with
    "Result in this paper"."""
    import zipfile
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    rows = []
    for tbl in re.findall(r"<w:tbl>.*?</w:tbl>", xml, re.S):
        trs = re.findall(r"<w:tr\b.*?</w:tr>", tbl, re.S)
        cells = [[ "".join(re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", c, re.S)).strip()
                   for c in re.findall(r"<w:tc\b.*?</w:tc>", tr, re.S)] for tr in trs]
        if not cells or not cells[0] or cells[0][0] != "Result in this paper":
            continue
        for c in cells[1:]:
            if len(c) >= 2 and re.fullmatch(r"IST\.[A-Za-z0-9_.']+", c[1]):
                rows.append((c[0].replace("&amp;", "&"), c[1]))
    if len(rows) < 60:
        raise SystemExit("Table H.1 yielded %d rows; is the paper current?" % len(rows))
    return rows


STATEMENT_KINDS = ("Theorem", "Proposition", "Corollary", "Lemma")


def statement_labels(text, kind):
    """Labels of statements of one kind cited in `text`: "Theorem 4",
    "Theorems 3 and 4", "Proposition B.0b"."""
    labels = set()
    for m in re.finditer(r"\b%ss?\s+((?:[A-H]?\d+(?:\.\d+)*[a-z]?[\u2032']*"
                         r"(?:\([a-z]+[\u2032']?\))?(?:\s*(?:,|and|to)\s*)?)+)" % kind, text):
        for lab in re.findall(r"[A-H]?\d+(?:\.\d+)*[a-z]?[\u2032']*", m.group(1)):
            labels.add(lab)
    return labels


def check_docstrings_against_table(rows, docs):
    """A declaration Table H.1 lists against "Theorem k" whose docstring cites
    theorems but never Theorem k is documented as a different result."""
    problems = []
    for result, name in rows:
        m = re.match(r"(%s)\s+([A-H]?\d+(?:\.\d+)*[a-z]?[\u2032']*)" % "|".join(STATEMENT_KINDS), result)
        if not m or name not in docs:
            continue
        kind, label = m.group(1), m.group(2)
        cited = statement_labels(docs[name][1], kind)
        if cited and label not in cited:
            problems.append("%s: Table H.1 lists it against %s %s, its docstring cites %s"
                            % (name, kind, label, ", ".join("%s %s" % (kind, c) for c in sorted(cited))))
    return problems


def pinned(path, command):
    """Names pinned by `#print axioms NAME` or `#check @NAME` in a report file."""
    text = open(path, encoding="utf-8").read()
    if command == "axioms":
        return set(re.findall(r"^#print axioms\s+(\S+)\s*$", text, re.M))
    return set(re.findall(r"^#check @(\S+)\s*$", text, re.M))


def cited_names():
    cited = {}
    targets = [
        os.path.join(FORMAL, "README.md"),
        os.path.join(REPO, "README.md"),
        os.path.join(FORMAL, "AxiomReport.lean"),
        paper_path(),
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
    # Resolved by Lean, exactly. A name whose last component exists elsewhere
    # is not the name the document gives.
    found, docs = query_environment(set(cited))
    missing = {name: where for name, where in sorted(cited.items()) if not found[name]}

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
    print("docstrings read from environment : %d" % len(docs))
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

    rows = table_h1_rows(paper_path())
    h1 = {name for _, name in rows}
    no_footprint = sorted(h1 - pinned(os.path.join(FORMAL, "AxiomReport.lean"), "axioms"))
    no_signature = sorted(h1 - pinned(os.path.join(FORMAL, "SignatureReport.lean"), "check"))
    print("Table H.1 declarations           : %d" % len(h1))
    if no_footprint or no_signature:
        if no_footprint:
            print("\nCITED IN TABLE H.1 WITHOUT A PINNED FOOTPRINT (%d):" % len(no_footprint))
            for n in no_footprint:
                print("   ", n)
        if no_signature:
            print("\nCITED IN TABLE H.1 WITHOUT A PINNED SIGNATURE (%d):" % len(no_signature))
            for n in no_signature:
                print("   ", n)
        print("\nA result the paper cites must have both pinned: the footprint for")
        print("declared axioms, the signature for assumptions carried by arguments.")
        return 1

    disagree = check_docstrings_against_table(rows, docs)
    if disagree:
        print("\nDOCSTRING AND TABLE H.1 NAME DIFFERENT STATEMENTS (%d):" % len(disagree))
        for d in disagree:
            print("   ", d)
        return 1
    print("Every Table H.1 result has its footprint and signature pinned, and no")
    print("docstring names a different statement from the one the table gives.")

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
