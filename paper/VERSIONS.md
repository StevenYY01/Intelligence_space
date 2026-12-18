# Which paper each tag carries

The repository holds one paper. This table records which file that was at each
tag, and whether the file's name agreed with the tag.

| tag | paper file at that tag | blob | name agrees |
|---|---|---|---|
| `v4.7` | `intelligence_space_v4_7.docx` | `ffbcd13e` | yes |
| `v4.71` | `intelligence_space_v4_71.docx` | `c44496e4` | yes |
| `v4.72` | `intelligence_space_v4_71.docx` | `a39743fe` | **no** |
| `v4.73` | `intelligence_space_v4_71.docx` | `a39743fe` | **no** |
| `v4.74` | `intelligence_space_v4_74.docx` | — | yes |
| `v4.75` | `intelligence_space_v4_75.docx` | — | yes |
| `v4.76` | `intelligence_space_v4_76.docx` | — | yes |
| `v4.8` | `intelligence_space_v4_8.docx` | — | yes |

Two things the table shows and a sentence would not.

**The name lagged the content by two revisions.** The file created as
`intelligence_space_v4_71.docx` was modified in thirteen commits after it was
named. By the time tag `v4.72` was placed it contained the equation-level
audit's seven corrections, the correction to Equation (B.9), two corrections
made inside proofs, the corrected axiom disclosure and the note recording which
hypothesis Theorem 4 uses. None of that is v4.71. The running head of the
document said `v4.71` throughout, and so did the arXiv export of v4.72.

**`v4.73` changed no paper.** Its blob is `v4.72`'s. That tag marks the
negative-control work, the twelve field docstrings and the limiting-case
checks, all of which are in the development and the tooling. A tag whose paper
is unchanged from its predecessor is not a defect; recording it is the point of
this file.

The history is left as it is. Moving a tag to make the table tidier would make
the repository disagree with the arXiv and JAIR material already sent out under
these numbers, and this project's argument is about verifiability.

## The rule from v4.74 onward

`tools/paper.py` asserts three things, and fails otherwise:

1. `paper/` holds exactly one `intelligence_space_v4_*.docx`.
2. The version in the running head equals the version in the filename.
3. When `HEAD` carries tags, one of them equals the version in the filename.

An untagged commit asserts nothing about the version, because it is work in
progress. The tag is the point at which the claim is made, which is why the tag
is where this is enforced — and it is exactly the point at which the claim went
wrong twice above.

`audit/tools/negative_controls.py` carries `paper-version-drift`, which puts a
stale version in the running head and confirms the check reports it.

## Where the other copies live

The paper of record is `paper/`. Submission copies are derived from it and are
not held here; each carries a recorded delta from the paper of record, and
`audit/tools/docx_diff.py` is what re-derives that delta.

Two deltas exist today, and both are venue formatting rather than content:

- **arXiv.** No `Keywords` / `MSC 2020` / `ACM CCS` block. The abstract is the
  same single paragraph the paper of record carries.
- **JAIR.** The journal's template supplies its own contents listing, so the
  manual `Contents` block is dropped. From v4.8 the JAIR submission is not a
  Word copy at all: the journal's Author Kit requires its LaTeX template for
  submission, and the copy is derived from the paper of record by the checked
  conversion in `latex/`, with every delta it applies stated in
  `audit/tools/tex_jair.py`. `make_submission.py --venue jair` still produces
  the Word copy, which is no longer what is submitted.
