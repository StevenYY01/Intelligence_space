#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
make_submission.py
Derive a venue copy of the paper from the paper of record.

The repository holds one paper. Every submission copy is that paper minus or
plus a small, named set of paragraphs. Until v4.74 those copies were separate
documents maintained by hand, and they diverged: the arXiv copy gained a
contributions section and a reading guide that the repository copy never
received, the repository copy gained a corrected axiom disclosure that took a
further export to reach arXiv, and both carried `v4.71` in the running head
after neither was v4.71. The delta was in nobody's head consistently and in no
file at all.

Here the delta is code. A venue copy cannot silently drift from the paper of
record, because it is not edited: it is regenerated. Each rule states how many
paragraphs it expects to remove, and a rule that removes a different number
fails rather than producing a document.

What a venue copy is allowed to differ by is deliberately narrow: front matter
a venue requires or forbids. Anything that changes an equation, a proof or a
claim belongs in the paper of record, where the audit apparatus can see it.

Usage:
    python3 audit/tools/make_submission.py --venue arxiv --outdir DIR
    python3 audit/tools/make_submission.py --venue jair  --outdir DIR
Exit:
    0 if the copy was written, 1 otherwise.
"""

import argparse
import os
import re
import shutil
import sys
import zipfile

sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
    "tools"))
from paper import paper_path, paper_version

# Each venue: the paragraphs to drop, and how many the rule must match.
# `starts` matches the flattened text of a paragraph at its start; `after`
# drops the named heading together with the paragraphs that follow it.
VENUES = {
    "arxiv": {
        "reason": "arXiv takes keywords and classifications as metadata in the "
                  "submission form, not in the document",
        "starts": [("Keywords:", 1), ("MSC 2020:", 1), ("ACM CCS:", 1)],
        "after": [],
    },
    "jair": {
        "reason": "the journal template generates its own contents listing",
        "starts": [],
        "after": [("Contents", 2)],
    },
}


def flat(p):
    """The text of a paragraph, mathematics included, for matching only."""
    return re.sub(r"\s+", " ", "".join(
        re.findall(r"<w:t(?:\s[^>]*)?>(.*?)</w:t>", p, re.S))).strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--venue", required=True, choices=sorted(VENUES))
    ap.add_argument("--outdir", required=True)
    ap.add_argument("--source", help="a paper other than the paper of record")
    args = ap.parse_args()

    src = args.source or paper_path()
    version = paper_version() if not args.source else re.search(
        r"_v(\d+)_(\d+)", os.path.basename(src)).expand(r"v\1.\2")
    rule = VENUES[args.venue]

    with zipfile.ZipFile(src) as z:
        names = z.namelist()
        data = {n: z.read(n) for n in names}
    xml = data["word/document.xml"].decode("utf-8")

    spans = list(re.finditer(r"<w:p\b.*?</w:p>", xml, re.S))
    drop = set()

    for lead, expected in rule["starts"]:
        hits = [i for i, m in enumerate(spans) if flat(m.group(0)).startswith(lead)]
        if len(hits) != expected:
            raise SystemExit(
                "rule '%s' expected %d paragraph(s), found %d. The paper of "
                "record has changed shape; fix the rule rather than the copy."
                % (lead, expected, len(hits)))
        drop.update(hits)

    for heading, following in rule["after"]:
        hits = [i for i, m in enumerate(spans) if flat(m.group(0)) == heading]
        if len(hits) != 1:
            raise SystemExit(
                "rule '%s' expected one heading, found %d." % (heading, len(hits)))
        drop.update(range(hits[0], hits[0] + 1 + following))

    out_xml = "".join(
        xml[(spans[i - 1].end() if i else 0):spans[i].start()] + (
            "" if i in drop else spans[i].group(0))
        for i in range(len(spans))) + xml[spans[-1].end():]

    data["word/document.xml"] = out_xml.encode("utf-8")

    os.makedirs(args.outdir, exist_ok=True)
    dst = os.path.join(args.outdir, "intelligence_space_%s_%s.docx"
                       % (version.replace(".", "_"), args.venue))
    tmp = dst + ".partial"
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        for n in names:
            z.writestr(n, data[n])
    shutil.move(tmp, dst)

    print("source     : %s" % os.path.basename(src))
    print("venue      : %s" % args.venue)
    print("reason     : %s" % rule["reason"])
    print("paragraphs : %d -> %d (%d dropped)"
          % (len(spans), len(spans) - len(drop), len(drop)))
    print("written    : %s" % dst)
    print()
    print("The PDF is exported from Word, not from this script: LibreOffice "
          "does not render every OMML construct this paper uses.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
