#!/usr/bin/env python3
"""
Check that every proof in the paper has been read step by step, and that the
record of that reading is about the proof as it now stands.

The paper is segmented into proofs: a proof starts at a paragraph that opens
with "Proof" and runs to the first end-of-proof mark, or to the next heading,
run-in subheading, statement or proof. Each proof is attributed to the nearest
numbered or unnamed statement above it, and identified by that statement's
label together with its ordinal among the proofs of that label (a result proved
in an appendix and deferred to there from the main text has two). Its text,
math included and linearised, is hashed.

The record, audit/PROOF_READING.md, holds one block per proof, opened by

    <!-- proof label="Theorem 1" ordinal="1" digest="0123456789abcdef" -->

and followed by a line "Status: read-stepwise." and a table of inferences whose
last column is a verdict beginning with one of the words in VERDICTS. A numbered
statement with no proof paragraph has a block opened by

    <!-- statement label="Corollary 7.2" -->

followed by "Status: no proof paragraph." and a line saying why.

The check fails when a proof has no block, a block names no proof, a digest
differs from the proof's current text (the proof changed after it was read), a
block lacks its status line or has no inference with a recognised verdict, or a
statement without a proof has no block. So a proof cannot be edited without
being read again, and a new proof cannot be added without being read.

Usage:
    python3 audit/tools/proof_coverage.py [--paper PATH] [--record PATH] [--skeleton]
Exit:
    0 if every check holds, 1 otherwise.
"""

import argparse
import hashlib
import os
import re
import sys
import zipfile
import xml.etree.ElementTree as ET

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "tools"))

from paper import paper_path                                  # noqa: E402

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"

LABEL = re.compile(r"\s*(Theorem|Proposition|Lemma|Corollary)"
                   r"(?:\s+((?:[A-Z]\.)?\d+(?:\.\d+)*[a-z]?['\u2032]?)(?=[\s.(,]|$)|(?=\s*[.(]))")
PROOF = re.compile(r"\s*Proof(?: of [^.]{1,60})?\s*[.:(]")
# Table cells name results without stating them.
NOT_STATEMENTS = ("Compact",)
END = ("\u25ab", "\u220e", "\u25a1", "\u25a0")
HEADINGS = ("Heading1", "Heading2", "Heading3")
VERDICTS = ("holds", "corrected", "deferred", "assumption", "definition")
FLOOR_PROOFS = 30
FLOOR_STATEMENTS = 25


def lin(el):
    """Text of an element with native math linearised, so that a change to a
    formula changes the text: x^{..}, x_{..}, (a)/(b), sqrt(..)."""
    tag = el.tag
    if tag in (M + "t", W + "t"):
        return el.text or ""

    def part(name):
        c = el.find(M + name)
        return lin(c) if c is not None else ""

    if tag == M + "sSup":
        return "%s^{%s}" % (part("e"), part("sup"))
    if tag == M + "sSub":
        return "%s_{%s}" % (part("e"), part("sub"))
    if tag == M + "sSubSup":
        return "%s_{%s}^{%s}" % (part("e"), part("sub"), part("sup"))
    if tag == M + "f":
        return "(%s)/(%s)" % (part("num"), part("den"))
    if tag == M + "rad":
        return "sqrt(%s)" % part("e")
    if tag == M + "d":
        pr = el.find(M + "dPr")
        beg, end = "(", ")"
        if pr is not None:
            b, e = pr.find(M + "begChr"), pr.find(M + "endChr")
            if b is not None:
                beg = b.get(M + "val") or ""
            if e is not None:
                end = e.get(M + "val") or ""
        return beg + ", ".join(lin(c) for c in el.findall(M + "e")) + end
    if tag.endswith("Pr") or tag in (W + "rPr", W + "pPr"):
        return ""
    return "".join(lin(c) for c in el)


def paragraphs(path):
    with zipfile.ZipFile(path) as z:
        root = ET.fromstring(z.read("word/document.xml"))
    out = []
    for p in root.find(W + "body").iter(W + "p"):
        st = p.find(W + "pPr/" + W + "pStyle")
        out.append({"style": st.get(W + "val") if st is not None else "",
                    "text": re.sub(r"\s+", " ", lin(p)).strip()})
    return out


def label_of(text, style=""):
    if style in NOT_STATEMENTS:
        return None
    m = LABEL.match(text)
    if not m:
        return None
    return "%s %s" % (m.group(1), m.group(2)) if m.group(2) else "%s (unnamed)" % m.group(1)


def run_in_subheading(p):
    t = p["text"]
    return p["style"] == "FirstParagraph" and len(t) < 80 and not t.endswith(
        (".", ":") + END)


def segment(ps):
    """Proofs as (label, text) in document order, and the labels of every
    statement in the paper."""
    proofs, statements = [], []
    for k, p in enumerate(ps):
        lab = label_of(p["text"], p["style"])
        if lab and not lab.endswith("(unnamed)"):
            statements.append(lab)
        if not PROOF.match(p["text"]):
            continue
        j = k
        ended = p["text"].endswith(END)
        while not ended:
            nxt = ps[j + 1] if j + 1 < len(ps) else None
            if nxt is None or nxt["style"] in HEADINGS or run_in_subheading(nxt) \
                    or label_of(nxt["text"], nxt["style"]) or PROOF.match(nxt["text"]):
                break
            j += 1
            ended = ps[j]["text"].endswith(END)
        owner = None
        for b in range(k - 1, -1, -1):
            owner = label_of(ps[b]["text"], ps[b]["style"])
            if owner:
                break
        if owner is None:
            raise SystemExit("a proof at paragraph %d has no statement above it" % k)
        proofs.append((owner, "\n".join(ps[x]["text"] for x in range(k, j + 1))))
    return proofs, statements


def identified(proofs):
    seen, out = {}, []
    for owner, text in proofs:
        seen[owner] = seen.get(owner, 0) + 1
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]
        out.append((owner, seen[owner], digest, text))
    return out


BLOCK = re.compile(r'<!--\s*(proof|statement)\s+label="([^"]+)"'
                   r'(?:\s+ordinal="(\d+)")?(?:\s+digest="([0-9a-f]{16})")?\s*-->')


def record_blocks(text):
    marks = list(BLOCK.finditer(text))
    out = []
    for n, m in enumerate(marks):
        end = marks[n + 1].start() if n + 1 < len(marks) else len(text)
        body = text[m.end():end]
        # A block ends at the next heading of the same or a higher level.
        h = re.search(r"\n#{1,3} ", body)
        if h:
            body = body[:h.start()]
        out.append({"kind": m.group(1), "label": m.group(2),
                    "ordinal": int(m.group(3)) if m.group(3) else None,
                    "digest": m.group(4), "body": body})
    return out


def verdict_rows(body):
    rows = 0
    for line in body.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 4 and cells[0].isdigit() and cells[-1].lower().startswith(VERDICTS):
            rows += 1
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    ap.add_argument("--paper", default=None)
    ap.add_argument("--record", default=os.path.join(REPO, "audit", "PROOF_READING.md"))
    ap.add_argument("--skeleton", action="store_true",
                    help="print the markers the record needs, and exit")
    args = ap.parse_args()
    path = args.paper or paper_path()
    proofs, statements = segment(paragraphs(path))
    ids = identified(proofs)
    if len(ids) < FLOOR_PROOFS or len(set(statements)) < FLOOR_STATEMENTS:
        raise SystemExit("found %d proofs and %d statements; the paper was not read"
                         % (len(ids), len(set(statements))))
    proved = {owner for owner, _ in proofs}
    unproved = sorted(set(statements) - proved, key=statements.index)

    if args.skeleton:
        for owner, n, digest, text in ids:
            print('<!-- proof label="%s" ordinal="%d" digest="%s" -->   %s'
                  % (owner, n, digest, text[:70]))
        for lab in unproved:
            print('<!-- statement label="%s" -->' % lab)
        return 0

    blocks = record_blocks(open(args.record, encoding="utf-8").read())
    problems = []
    want = {(o, n): d for o, n, d, _ in ids}
    have = {}
    for b in blocks:
        if b["kind"] == "proof":
            key = (b["label"], b["ordinal"])
            if key in have:
                problems.append("TWO RECORDS FOR %s, proof %s" % key)
            have[key] = b
            if key not in want:
                problems.append("RECORD NAMES NO PROOF OF THE PAPER: %s, proof %s" % key)
                continue
            if b["digest"] != want[key]:
                problems.append("PROOF CHANGED SINCE IT WAS READ: %s, proof %s (record %s, paper %s)"
                                % (key[0], key[1], b["digest"], want[key]))
            if "Status: read-stepwise." not in b["body"]:
                problems.append("NOT MARKED READ STEPWISE: %s, proof %s" % key)
            if verdict_rows(b["body"]) == 0:
                problems.append("NO INFERENCE WITH A VERDICT: %s, proof %s" % key)
    for key in want:
        if key not in have:
            problems.append("PROOF WITHOUT A RECORD: %s, proof %s" % key)
    stmt_blocks = {b["label"]: b for b in blocks if b["kind"] == "statement"}
    for lab in unproved:
        b = stmt_blocks.get(lab)
        if b is None:
            problems.append("STATEMENT WITHOUT A PROOF HAS NO RECORD: %s" % lab)
        elif "Status: no proof paragraph." not in b["body"]:
            problems.append("STATEMENT RECORD LACKS ITS STATUS LINE: %s" % lab)
    for lab in stmt_blocks:
        if lab not in unproved:
            problems.append("STATEMENT RECORD FOR A RESULT THAT %s: %s"
                            % ("HAS A PROOF" if lab in proved else "DOES NOT EXIST", lab))

    print("paper                     : %s" % os.path.relpath(path, REPO))
    print("proofs in the paper       : %d" % len(ids))
    print("statements without a proof: %d" % len(unproved))
    print("records                   : %d proofs, %d statements"
          % (len(have), len(stmt_blocks)))
    print("inferences recorded       : %d"
          % sum(verdict_rows(b["body"]) for b in blocks if b["kind"] == "proof"))
    if problems:
        print()
        print("PROOF COVERAGE FAILS (%d):" % len(problems))
        for p in problems:
            print("  " + p)
        return 1
    print()
    print("Every proof has a stepwise record about its current text, and every")
    print("statement without a proof has a record saying why.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
