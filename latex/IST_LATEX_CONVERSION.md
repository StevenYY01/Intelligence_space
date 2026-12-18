# Converting the paper to LaTeX for JAIR

JAIR requires its own LaTeX class, from the journal's Author Kit, for
submission as well as publication; the kit's README says so, and the
submissions page rejects without review a paper not in the journal's format.
The paper of record is a Word document. This directory converts the one into
the other, in two stages, and checks each.

## Why it is a conversion and not a rewrite

Retyping eighty pages and eighty-seven numbered display equations into LaTeX
would re-run, at once, the failure this repository's audit apparatus was built
after: Equation (B.9) was wrong because a correct intermediate step was
transcribed into a displayed equation with a fraction inverted, and it survived
five checks. Eighty-seven re-transcriptions is eighty-seven more chances at
that. A machine transcription is repeatable, which is not the same as correct,
so every stage is checked against the paper.

## Stage one: the checked conversion

`IST_body_<version>.tex` is pandoc's reading of the paper with display
equations promoted, the numbered bibliography carried verbatim, and the figures
taken as vector PDFs from the script that draws them.

```
pandoc paper/intelligence_space_v4_8.docx -t latex --wrap=preserve -o /tmp/raw.tex
python3 audit/tools/tex_promote.py /tmp/raw.tex /tmp/eq.tex --expect 87
python3 audit/tools/tex_bibliography.py paper/intelligence_space_v4_8.docx /tmp/eq.tex /tmp/bib.tex
python3 verification/make_figures.py --outdir figures --format pdf
python3 audit/tools/tex_figures.py paper/intelligence_space_v4_8.docx /tmp/bib.tex latex/IST_body_v4_8.tex
python3 audit/tools/tex_equations.py
```

`tex_promote.py` asserts the number of display equations it promoted, refuses
to renumber them, and reports any character pdfLaTeX cannot set.
`tex_bibliography.py` carries the reference entries across verbatim and
requires that every citation still points where it did. `tex_figures.py` keeps
the paper's figure numbers. `tex_equations.py` compares every equation with the
paper atom for atom and every fraction part for part.

## Stage two: the JAIR body

```
python3 audit/tools/tex_jair.py
cd latex && pdflatex IST_jair_submission.tex && biber IST_jair_submission \
         && pdflatex IST_jair_submission.tex && pdflatex IST_jair_submission.tex
python3 audit/tools/tex_jair.py --check --aux latex/IST_jair_submission.aux
```

`tex_jair.py` applies the deltas the template requires to the checked
conversion, each stated as code with the count it must meet: the title block,
keywords, classification codes and manual contents removed; the abstract
written to `IST_jair_abstract_<version>.tex` for the wrapper to read; headings
numbered by LaTeX, with the numbers LaTeX will produce simulated and required
to equal the paper's; author-year citations from `IST_references.bib`, with
names written beside a bracket folded into `\citet` only when they are the
entry's surnames; acknowledgements in `acks`, the references before the
appendices; Lean names in tables allowed to break. It compares every BibLaTeX
entry with the paper's entry of the same number, token by token. `--aux`
repeats the heading comparison against the compiled document.

`IST_jair_submission.tex` is the wrapper: the Author Kit's class options,
rights commands and BibLaTeX configuration unchanged, the front matter, and the
journal's reproducibility checklist as the final appendix. The kit's own files
are carried unmodified, as the kit requires:

| file | sha256 |
|---|---|
| `jair.cls` | `b203f8fe198a82afececa5fc5c2641fa529e3aa05b82b329bcf5891be339fc68` |
| `acmart.cls` | `b174b1003076b63285ef5fcbc0469ce26206b70f6259922be82f96425d227693` |
| `acmauthoryear.bbx` | `267dc31eb08af3524b12ac76d4e95fa6604022c2ae171eaa13b3af2220749f34` |
| `acmauthoryear.cbx` | `cb22394f982fcaf8ed7f0df34234696f45fc130afcf9ee3cd1260805ad2170d1` |
| `acmdatamodel.dbx` | `a5bab6fed4585780632607ef2790ee8797864244a4b80bc0c4e3bfcb76b0c2bc` |

They come from the Author Kit at
https://www.jair.org/index.php/jair/libraryFiles/downloadPublic/6 (the zip
downloaded on 17 December 2026 had sha256
`5e91f9f12c1793c97c36e9d16e0822347e0c66e01a5cb35f93913468af784826`). The
build needs a TeX installation with the Libertine and newtx fonts, BibLaTeX and
biber.

## What is generated and what is committed

The bodies and the abstract are generated and committed anyway. Regenerating
them needs pandoc and TeX, which not every reader has; checking them needs only
Python, since every checker reads the `.docx` and the `.tex` and compares them.
A conversion that cannot be audited without the toolchain that produced it is
not an audited conversion, so the files under audit are present. Every checker
named here runs with no arguments against the files of the paper of record,
named by its version, so a check on every commit cannot be left pointing at an
old body. The figures are not committed as PDFs, apart from Figure 6; the
script draws them.

## State at v4.8

Eighty-seven equations promoted; eighty-four agreeing atom for atom and part
for part, three whose notation differs and whose content is recorded in
`INSPECTED` after being read, none unverified. Forty-five reference entries
carried across, all ninety-one citation instances pointing where they did.
Six captions with their figures. In the JAIR body, eighty-five numbered
headings with the paper's numbers, confirmed against the compiled labels;
forty-five BibLaTeX entries agreeing with the paper token for token;
forty-seven citations folded into `\citet` and thirty-six kept parenthetical;
the ninety-one cited entries in the paper's order. pdfLaTeX and biber exit zero,
with no errors, no undefined references and no biber warnings, over eighty
pages; one table heading is 2.8pt too wide.

The conversion found three defects in its own tools, each now fixed and each
with a negative control: a citation range `[16–20]` was read as its two
endpoints, on both sides of the comparison; Greek letters in prose, below
U+2000, were not reported as characters pdfLaTeX cannot set; and an inverted
fraction was filed with harmless reorderings to be read by eye, because it
keeps every atom and only moves them.

## Not done

- **Cross references are text.** "Section 7.1", "Theorem 3" and
  "Equation (30)" are written out rather than resolved through `\ref`. The
  labels exist -- `\eqref{eq:30}` resolves -- but nothing uses them yet.
- **The volume, article number and date in the running foot are the Author
  Kit's placeholders**, as is the associate editor; the journal sets them.
- **The author's e-mail address and ORCID** are not in the front matter; the
  template asks for both where possible.
