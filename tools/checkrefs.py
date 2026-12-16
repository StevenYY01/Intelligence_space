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
  - one number given to two different statements: Proposition 9.2 and 9.3
    each named two results in v4.75, and the restatement of Proposition 8.2 in
    Appendix F carried a statement the body had replaced
  - one number given to two displayed equations
  - a reference in the Lean sources to a section, statement, axiom or equation
    that the paper does not contain, a statement cited under a title that is
    not its own, or a statement placed in a section it is not in: in v4.75 the
    Lean documentation still carried the numbering of v4.7, so that "Eq (9)"
    named two different equations in two modules, Theorem 3 was documented as
    Theorem 2, and Theorem 1 was placed in a Section 5.2 the paper no longer has

The structures that exist are read from the paper itself: its headings, the
statements that open a paragraph, and the tags of its displayed equations.
Until v4.75 they were constants here (the largest section, theorem and equation
number, and the set of appendices), which a new section or equation silently
outdated, and which accepted any number below the maximum.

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

FORMAL = os.path.join(REPO, "formal")

# Words too common to show that two titles name the same statement.
TITLE_STOPWORDS = {"with", "from", "that", "this", "under", "theorem", "proposition",
                   "corollary", "lemma", "definition", "part", "parts", "form", "step"}


def paragraphs(path):
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    out = []
    for para in re.findall(r"<w:p\b.*?</w:p>", xml, re.S):
        text = "".join(re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", para, re.S))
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


def paper_structures(path, body):
    """What the paper contains, read from the paper.

    sections   : heading numbers, "7", "7.1", "1.4.5", "B.0", "G.2.1"
    appendices : appendix letters
    statements : "Theorem 3" -> (title, section of first occurrence)
    axioms     : "II.5", "III.3a", ...
    equations  : tags of displayed equations
    """
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    sections, appendices, statements, axioms = set(), set(), {}, set()
    current = ""
    for para in re.findall(r"<w:p\b.*?</w:p>", xml, re.S):
        text = "".join(re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", para, re.S))
        text = re.sub(r"\s+", " ", text.replace("&amp;", "&")).strip()
        if re.search(r'<w:pStyle w:val="Heading\d"/>', para):
            m = re.match(r"(\d+(?:\.\d+)*|[A-H](?:\.\d+)+)\.\s", text)
            if m:
                current = m.group(1)
                sections.add(current)
            m = re.match(r"Appendix ([A-H])\.\s", text)
            if m:
                current = m.group(1)
                appendices.add(current)
        m = re.match(r"(?:\d+(?:\.\d+)*\.\s+)?Axiom ((?:I|II|III|IV)\.\d+)\s*\(", text)
        if m:
            axioms.add(m.group(1))
        m = re.match(r"\((III\.3[ab])\)", text)
        if m:
            axioms.add(m.group(1))
        m = STATEMENT.match(text)
        if not m and re.search(r'<w:pStyle w:val="Heading\d"/>', para):
            # A statement may be its own heading, "Definition 3.1 (Exogenous
            # Input)", with no full stop.
            m = re.match(r"(Theorem|Proposition|Lemma|Corollary|Definition)\s+(%s)\s*"
                         r"\(([^()]*)\)$" % STATEMENT_LABEL, text)
        if m:
            key = "%s %s" % (m.group(1), m.group(2))
            if key not in statements:
                statements[key] = ((m.group(3) or "").strip(), current)
    equations = set(display_equation_tags(path))
    # A paper that yields no structure was not read; every reference would then
    # be reported, or, worse, a check written against empty sets would pass.
    if len(sections) < 20 or len(statements) < 20 or len(equations) < 20 or len(axioms) < 10:
        raise SystemExit("the paper yielded %d sections, %d statements, %d equations and"
                         " %d axioms; it was not read" % (len(sections), len(statements),
                                                         len(equations), len(axioms)))
    return {"sections": sections, "appendices": appendices, "statements": statements,
            "axioms": axioms, "equations": equations}


EQ_LABEL = r"(?:\d{1,3}[a-z]?|[A-H]\.\d{1,2}[a-z]?)"
# A prime may follow a label (Proposition B.0\u2032); an apostrophe followed by
# "s" is a possessive ("Theorem 3's hypothesis"), not a prime.
STATEMENT_LABEL = r"[A-H]?\d+(?:\.\d+)*[a-z]?(?:\u2032|'(?!s))*"


def references(text):
    """Every reference in `text`, as (kind, label) pairs, with the statement
    references also carrying any title given in parentheses or after a colon."""
    refs = []
    for m in re.finditer(r"Sections?\s+(\d{1,2}(?:\.\d+)*|[A-H](?:\.\d+)+)\b", text):
        refs.append(("section", m.group(1).rstrip("."), None, m.start()))
    for m in re.finditer(r"Appendix\s+([A-H])(?:\.(\d+))?\b", text):
        refs.append(("appendix", m.group(1), None, m.start()))
        if m.group(2):
            refs.append(("section", "%s.%s" % (m.group(1), m.group(2)), None, m.start()))
    for m in re.finditer(r"Axioms?\s+((?:I|II|III|IV)\.\d+[ab]?)\b", text):
        refs.append(("axiom", m.group(1), None, m.start()))
    for m in re.finditer(r"\b(Theorem|Proposition|Corollary|Lemma|Definition)\s+(%s)"
                         r"(?:\*\*)?(?:\s*\(([A-Z][^()]{3,60})\)|\s*:\s*([A-Z][A-Za-z\- ]{3,60}))?"
                         % STATEMENT_LABEL, text):
        title = m.group(3) or m.group(4)
        refs.append(("statement", "%s %s" % (m.group(1), m.group(2)), title, m.start()))
    for m in re.finditer(r"(?:Eqs?\.?|Equations?)\s*((?:\(%s\)(?:\s*(?:,|and|-|\u2013)\s*)?)+)" % EQ_LABEL, text):
        for lab in re.findall(r"\((%s)\)" % EQ_LABEL, m.group(1)):
            refs.append(("equation", lab, None, m.start()))
    return refs


def same_title(cited, actual):
    """Whether a title given with a citation can be the statement's own title:
    at least one content word in common. A citation with no title, or a
    statement the paper leaves untitled, is not compared."""
    def words(t):
        return {w for w in re.findall(r"[a-z]{4,}", t.lower()) if w not in TITLE_STOPWORDS}
    a, b = words(cited), words(actual)
    return not a or not b or bool(a & b)


def check_lean_refs(known):
    """References from every Lean source file to the paper."""
    problems, count = [], 0
    for root, dirs, files in os.walk(FORMAL):
        dirs[:] = [d for d in dirs if d not in {".lake", "build"}]
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            path = os.path.join(root, f)
            rel = os.path.relpath(path, REPO)
            text = open(path, encoding="utf-8").read()
            for kind, label, title, pos in references(text):
                count += 1
                line = text.count("\n", 0, pos) + 1
                where = "%s:%d" % (rel, line)
                if kind == "section" and label not in known["sections"] and label not in known["appendices"]:
                    problems.append("%s  Section %s does not exist" % (where, label))
                elif kind == "appendix" and label not in known["appendices"]:
                    problems.append("%s  Appendix %s does not exist" % (where, label))
                elif kind == "axiom" and label not in known["axioms"]:
                    problems.append("%s  Axiom %s does not exist" % (where, label))
                elif kind == "equation" and label not in known["equations"]:
                    problems.append("%s  Equation (%s) does not exist" % (where, label))
                elif kind == "statement":
                    if label not in known["statements"]:
                        problems.append("%s  %s does not exist" % (where, label))
                        continue
                    actual, home = known["statements"][label]
                    if title and not same_title(title, actual):
                        problems.append("%s  %s cited as \"%s\"; the paper's title is \"%s\""
                                        % (where, label, title.strip(), actual))
                    # "Section X, Theorem k": the statement must lie in Section X.
                    before = text[max(0, pos - 30):pos]
                    m = re.search(r"Section\s+(\d{1,2}(?:\.\d+)*|[A-H](?:\.\d+)+),\s*$", before)
                    if m and not (home == m.group(1) or home.startswith(m.group(1) + ".")):
                        problems.append("%s  %s is in Section %s, cited as in Section %s"
                                        % (where, label, home, m.group(1)))
    if count < 300:
        raise SystemExit("the Lean sources yielded %d references; they were not read" % count)
    return count, problems


def check_internal_refs(body, known):
    """Section, statement, axiom, appendix and equation references in the
    paper's own text that name nothing the paper contains."""
    problems = []
    joined = " ".join(body)
    for kind, label, title, pos in references(joined):
        if kind == "section" and label not in known["sections"] and label not in known["appendices"]:
            problems.append("Section %s" % label)
        elif kind == "appendix" and label not in known["appendices"]:
            problems.append("Appendix %s" % label)
        elif kind == "statement" and label not in known["statements"]:
            problems.append(label)
        elif kind == "axiom" and label not in known["axioms"]:
            problems.append("Axiom %s" % label)
        elif kind == "equation" and label not in known["equations"]:
            problems.append("Equation (%s)" % label)
    return Counter(problems)


STATEMENT = re.compile(
    r"^(Theorem|Proposition|Lemma|Corollary|Definition)\s+"
    r"([A-H]?\d+(?:\.\d+)*[a-z]?[\u2032']*)\s*"
    r"(?:\(([^()]*(?:\([^()]*\)[^()]*)*)\))?\.(?:\s|$)")


def check_statement_numbers(body):
    """Numbers that label two different statements.

    A statement is a paragraph that opens with its label, an optional title in
    parentheses, and a full stop. A statement may be restated, as the proofs in
    the appendices do, but every occurrence of a label must carry the same
    title; a restatement whose title differs is a second result under the same
    number, or a stale copy of a statement that was revised in the body."""
    seen = {}
    for text in body:
        m = STATEMENT.match(text)
        if not m:
            continue
        key = "%s %s" % (m.group(1), m.group(2))
        title = re.sub(r"\s+", " ", (m.group(3) or "")).strip().lower()
        seen.setdefault(key, set()).add(title)
    return sorted(k for k, titles in seen.items() if len(titles) > 1)


def display_equation_tags(path, with_math=False):
    """The tag of every displayed equation: a paragraph carrying native math
    whose only text outside the math is a parenthesised number. A paragraph
    with words beside its math, such as a row of the notation table that ends
    in a reference like "Eq (6)", is not a display.

    With `with_math`, each tag comes with the text of the display's math, so a
    caller can see what the number is attached to."""
    xml = zipfile.ZipFile(path).read("word/document.xml").decode("utf-8")
    tags = []
    for para in re.findall(r"<w:p\b.*?</w:p>", xml, re.S):
        if "<m:oMath" not in para:
            continue
        outside = re.sub(r"<m:oMath\b.*?</m:oMath>", "", para, flags=re.S)
        text = "".join(re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", outside, re.S)).strip()
        m = re.fullmatch(r"\((\d{1,3}|[A-H]\.\d{1,2}[a-z]?)\)", text)
        if m:
            if with_math:
                math = "".join(re.findall(r"<m:t(?:\s[^>]*)?>(.*?)</m:t>", para, re.S))
                tags.append((m.group(1), math))
            else:
                tags.append(m.group(1))
    return tags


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

    twice = check_statement_numbers(body)
    if twice:
        failures += 1
        print("\nSTATEMENT NUMBERED TWICE (%d): %s" % (len(twice), ", ".join(twice)))
        print("Each number names one statement; a restatement must carry its title.")

    tags = display_equation_tags(path)
    eq_twice = sorted(k for k, v in Counter(tags).items() if v > 1)
    if eq_twice:
        failures += 1
        print("\nEQUATION NUMBERED TWICE (%d): %s" % (len(eq_twice), ", ".join(eq_twice)))

    print("numbered statements: %d" % len({STATEMENT.match(t).group(1) + " " +
                                            STATEMENT.match(t).group(2)
                                            for t in body if STATEMENT.match(t)}))
    print("displayed equations: %d" % len(tags))

    known = paper_structures(path, body)
    print("sections, appendices, axioms: %d, %d, %d" % (len(known["sections"]),
          len(known["appendices"]), len(known["axioms"])))
    dangling = check_internal_refs(body, known)
    if dangling:
        failures += 1
        print("\nREFERENCES TO STRUCTURES THAT DO NOT EXIST:")
        for k, v in sorted(dangling.items()):
            print("  %-20s x%d" % (k, v))

    count, lean_problems = check_lean_refs(known)
    print("references from the Lean sources: %d" % count)
    if lean_problems:
        failures += 1
        print("\nLEAN SOURCES REFER TO THE PAPER WRONGLY (%d):" % len(lean_problems))
        for problem in lean_problems:
            print("  " + problem)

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
