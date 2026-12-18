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

  - a citation that names its authors wrongly. Where the text names the
    authors beside the bracket -- "Legg and Hutter [8]", "Jin et al. [15]",
    "Wilson [22]" -- the names must be the surnames of that entry, spelled as
    the entry spells them, and the form must fit the entry: one name for a
    single author, both for two, "et al." only for three or more. v4.76 credited
    the single-author monograph [33] to "Cobzas, Miculescu, and Nicolae", and
    three of its four citations of [14] dropped half of a compound surname;
    both were found by this check when it was written for v4.8

What it cannot catch: whether a citation is to the right work, or whether the
claim attributed to a source is one the source supports. Those require reading
the sources, and were done by hand for this version. A name the text gives to
a work rather than to its authors -- "the Noise-to-Meaning framework [19]" --
is not read as an attribution when it ends in a lower-case word; the few that
are capitalised are listed in NAMED_WORKS with the reason each is not a claim
about authorship.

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
            # A range names every entry in it: until v4.8 "[16\u201320]" was
            # counted as a citation of 16 and 20 only.
            for part in inner.split(","):
                m2 = re.fullmatch(r"\s*(G?)(\d{1,2})\s*[\u2013\-]\s*G?(\d{1,2})\s*", part)
                if m2:
                    for k in range(int(m2.group(2)), int(m2.group(3)) + 1):
                        counts[m2.group(1) + str(k)] += 1
                    continue
                for r in re.findall(r"G?\d{1,2}", part):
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


# Capitalised phrases standing beside a citation that name a work, not its
# authors. Each is (phrase, entry number): exempt only for that entry.
NAMED_WORKS = {
    ("NtM", "19"): "the abbreviation the text defines for the Noise-to-Meaning "
                   "framework of [19], used in the comparison table",
    ("The G\u00f6del Agent", "18"): "the name of the system [18] introduces",
}

# Lower-case particles that belong to a surname: "van den Driessche".
SURNAME_PARTICLES = {"van", "den", "der", "de", "von", "du", "la", "le", "del", "da"}

INITIAL = r"(?:[A-Z\u00c0-\u017f][a-z]?\.(?:-[A-Z]\.)?)"
PERSON = re.compile(r"^(?:%s\s+)+(\S.*)$" % INITIAL)


def entry_surnames(text):
    """The surnames of an entry's authors, in order, read from the text before
    its title; a corporate author is returned whole. Returns (names, corporate)."""
    body = re.sub(r"^\[G?\d{1,2}\]\s*", "", text)
    first = body.split(", ")[0]
    if not PERSON.match(first.replace("and ", "", 1)):
        return [re.split(r"\s+\(", first)[0].strip()], True
    names = []
    for segment in body.split(", "):
        parts = [x for x in re.split(r"^and\s+|\s+and\s+", segment) if x]
        matched = [PERSON.match(x) for x in parts]
        if not all(matched):
            break
        names.extend(m.group(1).strip() for m in matched)
    return names, False


def is_name_word(word):
    return bool(word) and (word[0].isupper() or word in SURNAME_PARTICLES)


def name_run(words):
    """The longest run of capitalised words (with surname particles inside it)
    at the end of a word list, as a string; empty if the last word is not one."""
    run = []
    for w in reversed(words):
        if w.startswith("(") and is_name_word(w[1:]):
            run.insert(0, w[1:])
            break
        if (not is_name_word(w) or w.endswith((".", ",", ";", ":", "(", ")"))
                or re.search(r"[\u2019']s$", w)):
            break
        run.insert(0, w)
    while run and run[0] in SURNAME_PARTICLES:
        run.pop(0)
    return " ".join(run)


def attributed_names(before):
    """What the words immediately before a citation bracket claim about its
    authors: ("etal", [first]), ("list", [names]), ("single", [name]), or None
    when they make no claim."""
    words = before.replace("\u00a0", " ").split()
    if not words:
        return None
    if len(words) >= 2 and words[-2] == "et" and words[-1] == "al.":
        run = name_run(words[:-2])
        return ("etal", [run]) if run else None
    last = name_run(words)
    if not last:
        return None
    rest = words[:len(words) - len(last.split())]
    if rest and rest[-1] == "and":
        names = [last]
        rest = rest[:-1]
        while rest:
            tail = rest[-1]
            core = tail[:-1] if tail.endswith(",") else tail
            if not tail.endswith(",") and names != [last]:
                break
            run = name_run(rest[:-1] + [core])
            if not run:
                break
            names.insert(0, run)
            rest = rest[:len(rest) - len(run.split())]
            if not rest or not rest[-1].endswith(","):
                break
        if len(names) > 1:
            return ("list", names)
    if rest and re.search(r"[\u2019']s$", rest[-1]):
        owner = name_run(rest[:-1] + [re.sub(r"[\u2019']s$", "", rest[-1])])
        return ("possessive", [owner]) if owner else None
    return ("single", [last])


def check_attribution(body, reflists):
    """Names written beside a citation, against the surnames of the entry."""
    entries = {}
    for t in reflists:
        m = re.match(r"\[(G?\d{1,2})\]", t)
        if m:
            entries[m.group(1)] = entry_surnames(t)
    problems = []
    checked = 0
    for t in body:
        for m in re.finditer(r"\[(G?\d{1,2})\]", t):
            num = m.group(1)
            claim = attributed_names(t[max(0, m.start() - 160):m.start()])
            if claim is None or num not in entries:
                continue
            kind, names = claim
            if (" ".join(names), num) in NAMED_WORKS:
                continue
            surnames, corporate = entries[num]
            checked += 1
            where = "%s [%s]" % (", ".join(names) if kind != "etal"
                                 else names[0] + " et al.", num)
            actual = ", ".join(surnames)
            if kind == "etal":
                if names[0] != surnames[0]:
                    problems.append("%s: the first author of [%s] is %s"
                                    % (where, num, surnames[0]))
                elif len(surnames) < 3 and not corporate:
                    problems.append("%s: [%s] has %d author(s) (%s); \"et al.\" "
                                    "is for three or more" % (where, num,
                                                              len(surnames), actual))
            elif kind == "possessive":
                # The run may begin with a sentence-initial word ("Where
                # Smart's ..."), so the owner is accepted when it ends with the
                # first author's surname on a word boundary.
                owner = names[0]
                if owner != surnames[0] and not owner.endswith(" " + surnames[0]):
                    problems.append("%s's ... [%s]: the first author of [%s] is %s"
                                    % (owner, num, num, surnames[0]))
            elif kind == "list":
                if names != surnames:
                    problems.append("%s: the authors of [%s] are %s"
                                    % (where, num, actual))
            else:
                if names[0] != surnames[0]:
                    problems.append("%s: the author of [%s] is %s"
                                    % (where, num, actual))
                elif len(surnames) > 1:
                    problems.append("%s: [%s] has %d authors (%s); naming one "
                                    "attributes the work to them alone"
                                    % (where, num, len(surnames), actual))
    # "X et al." with no bracket beside it still names a first author, and
    # must name the first author of some entry with three or more authors.
    firsts = {names[0] for names, corporate in entries.values()
              if len(names) >= 3 or corporate}
    for t in body:
        for m in re.finditer(r"et al\.(?!\s*\[)", t):
            run = name_run(t[max(0, m.start() - 80):m.start()].replace("\u00a0", " ").split())
            if not run:
                continue
            checked += 1
            # As for a possessive, the run may begin with a sentence-initial
            # word ("Where Melo et al."), so it is accepted when it ends with
            # a first author's surname on a word boundary.
            if run not in firsts and not any(run.endswith(" " + f) for f in firsts):
                problems.append("%s et al. (no bracket): no entry with three or more "
                                "authors has %s as its first author" % (run, run))
    return checked, problems


def check_bare_year(body):
    """Author-year citations left over from an earlier citation style."""
    joined = " ".join(body)
    hits = re.findall(r"\b[A-Z][A-Za-z\u2019\u00c0-\u017f\-]+\s*\((?:19|20)\d{2}\)", joined)
    # The parenthesised form, "(Gisin 1990)", which v4.76 still carried beside
    # the bracket [38] that replaced it.
    hits += re.findall(r"\((?:see\s+)?[A-Z][A-Za-z\u2019\u00c0-\u017f\-]+(?:\s+et al\.|\s+and\s+"
                       r"[A-Z][A-Za-z\u2019\u00c0-\u017f\-]+)?,?\s+(?:19|20)\d{2}[a-z]?\)", joined)
    # A parenthesised year attached to a word that is not a surname is fine.
    return [h for h in hits if not h.lower().lstrip("(").startswith(
        ("figure", "table", "eq", "version", "volume", "section", "appendix"))]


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

    checked, attribution = check_attribution(body, reflists)
    print("citations naming their authors: %d" % checked)
    if attribution:
        failures += 1
        print("\nCITATIONS THAT NAME THEIR AUTHORS WRONGLY (%d):" % len(attribution))
        for problem in attribution:
            print("  " + problem)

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
    print("Note: this checks structure, and the authors a citation names against its")
    print("entry. Whether each citation points to the right work, and whether the")
    print("claim made about it is one the source supports, cannot be checked")
    print("mechanically.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
