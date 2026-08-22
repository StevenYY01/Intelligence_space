#!/usr/bin/env python3
"""
Check the paper's internal consistency: bibliography structure and
cross-references.

What this catches, all of which occurred at least once in this manuscript:
  - a source cited in the text with no entry in the reference list
  - an entry in the reference list that nothing cites
  - a citation numbered beyond the end of the list
  - a bare author-year citation left over from an earlier draft
  - a reference to a section, theorem, or equation number that does not exist
  - a duplicate entry number

What it cannot catch: whether a citation is to the right work, or whether the
claim attributed to a source is one the source supports. Those require reading
the sources, and were done by hand for this version.

Usage:
    python3 tools/checkrefs.py [path/to/paper.docx]
"""
import os
import re
import sys
import zipfile
from collections import Counter

from paper import paper_path

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT = paper_path()

# Structures the text refers to. A reference outside these ranges is a typo or
# a leftover from a renumbering.
MAX_SECTION = 11
MAX_THEOREM = 6
MAX_EQUATION = 66
APPENDICES = set("ABCDEFGH")


def paragraphs(path):
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    out = []
    for para in re.findall(r"<w:p\b.*?</w:p>", xml, re.S):
        text = "".join(re.findall(r"<w:t[^>]*>(.*?)</w:t>", para, re.S))
        text = text.replace("&amp;", "&").replace("&lt;", "<").replace("&gt;", ">")
        out.append(re.sub(r"\s+", " ", text).strip())
    return out


def split_at_references(paras):
    """Body paragraphs and the reference list.

    Two headings are recognised because the Appendix G entries were carried in
    a second list until v4.74, when they were merged into the main one as
    [37]-[43]. A paper that still separates them is read correctly, and one
    that does not needs no change here."""
    heads = [i for i, t in enumerate(paras)
             if t in ("References", "References for Appendix G")]
    if not heads:
        raise SystemExit("no reference heading found; is this the right file?")
    first = min(heads)
    return paras[:first], paras[first:]


def cited(body):
    """Every reference number appearing in a citation bracket."""
    counts = Counter()
    for t in body:
        for m in re.finditer(r"\[([^\]]{1,40})\]", t):
            inner = m.group(1)
            if not re.fullmatch(r"[\dG,\s\u2013\-]+", inner):
                continue
            for r in re.findall(r"G?\d{1,2}", inner):
                counts[r] += 1
    return counts


def listed(reflists):
    """Every entry number in the reference lists, in order."""
    order = []
    for t in reflists:
        m = re.match(r"\[(G?\d{1,2})\]", t)
        if m:
            order.append(m.group(1))
    return order


def check_internal_refs(body):
    """Section, theorem, and equation numbers that do not exist."""
    problems = []
    joined = " ".join(body)
    for m in re.finditer(r"Section\s+(\d{1,2})(?:\.\d+)*", joined):
        if int(m.group(1)) > MAX_SECTION:
            problems.append("Section %s" % m.group(1))
    for m in re.finditer(r"Theorem\s+(\d{1,2})", joined):
        if int(m.group(1)) > MAX_THEOREM:
            problems.append("Theorem %s" % m.group(1))
    for m in re.finditer(r"Eqs?\.?\s*\((\d{1,3})\)|Equations?\s*\((\d{1,3})\)", joined):
        n = m.group(1) or m.group(2)
        if int(n) > MAX_EQUATION:
            problems.append("Equation (%s)" % n)
    for m in re.finditer(r"Appendix\s+([A-Z])\b", joined):
        if m.group(1) not in APPENDICES:
            problems.append("Appendix %s" % m.group(1))
    return Counter(problems)


def check_bare_year(body):
    """Author-year citations left over from an earlier citation style."""
    joined = " ".join(body)
    hits = re.findall(r"\b[A-Z][A-Za-z\u2019\u00c0-\u017f\-]+\s*\((?:19|20)\d{2}\)", joined)
    # A parenthesised year attached to a word that is not a surname is fine.
    return [h for h in hits if not h.lower().startswith(("figure", "table", "eq"))]


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT
    if not os.path.exists(path):
        raise SystemExit("paper not found: %s" % path)

    paras = paragraphs(path)
    body, reflists = split_at_references(paras)
    c = cited(body)
    order = listed(reflists)
    entries = set(order)

    print("reference entries : %d" % len(order))
    print("distinct cited    : %d" % len(c))
    print("citation instances: %d" % sum(c.values()))

    failures = 0

    dupes = [k for k, v in Counter(order).items() if v > 1]
    if dupes:
        failures += 1
        print("\nDUPLICATE ENTRY NUMBERS: %s" % ", ".join(sorted(dupes)))

    uncited = sorted(entries - set(c), key=lambda x: (len(x), x))
    if uncited:
        failures += 1
        print("\nLISTED BUT NEVER CITED (%d): %s" % (len(uncited), ", ".join(uncited)))
        print("Either cite them or remove them; an uncited entry is padding.")

    unlisted = sorted(set(c) - entries, key=lambda x: (len(x), x))
    if unlisted:
        failures += 1
        print("\nCITED BUT NOT LISTED (%d): %s" % (len(unlisted), ", ".join(unlisted)))
        print("The text cites a source the reference list does not contain.")

    bare = check_bare_year(body)
    if bare:
        failures += 1
        print("\nBARE AUTHOR-YEAR CITATIONS (%d): %s" % (len(bare), ", ".join(bare)))
        print("This manuscript numbers its citations; these are leftovers.")

    dangling = check_internal_refs(body)
    if dangling:
        failures += 1
        print("\nREFERENCES TO STRUCTURES THAT DO NOT EXIST:")
        for k, v in sorted(dangling.items()):
            print("  %-20s x%d" % (k, v))

    if failures:
        print("\n%d category or categories of problem found." % failures)
        return 1

    print("\nBibliography and cross-references are internally consistent.")
    print("Note: this checks structure only. Whether each citation points to the")
    print("right work, and whether the claim made about it is one the source")
    print("supports, cannot be checked mechanically.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
