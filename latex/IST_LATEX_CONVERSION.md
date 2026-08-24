# Converting the paper to LaTeX for JAIR

JAIR requires its own format, based on ACM's LaTeX style, from Volume 83
onward, and will reject a submission that does not use it without review. The
paper of record is a Word document. This directory converts the one into the
other.

## Why it is a conversion and not a rewrite

Retyping forty-five pages and eighty-eight numbered display equations into
LaTeX would re-run, at once, the failure this repository's audit apparatus was
built after: Equation (B.9) was wrong because a correct intermediate step was
transcribed into a displayed equation with a fraction inverted, and it survived
five checks. Eighty-eight re-transcriptions is eighty-eight more chances at
that.

A machine transcription is repeatable, which is not the same as correct. So the
conversion is checked: `audit/tools/tex_equations.py` reduces every numbered
equation on both sides to a sequence of content atoms and requires them to
agree. What it catches and what it does not are stated in its own docstring.

## Running it

```
pandoc paper/intelligence_space_v4_74.docx -t latex --wrap=preserve -o /tmp/raw.tex
python3 audit/tools/tex_promote.py /tmp/raw.tex /tmp/eq.tex --expect 88
python3 audit/tools/tex_bibliography.py paper/intelligence_space_v4_74.docx /tmp/eq.tex /tmp/bib.tex
python3 verification/make_figures.py --outdir figures --format pdf
python3 audit/tools/tex_figures.py paper/intelligence_space_v4_74.docx /tmp/bib.tex latex/IST_body_v4_74.tex
python3 audit/tools/tex_equations.py paper/intelligence_space_v4_74.docx latex/IST_body_v4_74.tex
cd latex && pdflatex -interaction=nonstopmode IST_jair_submission.tex && pdflatex -interaction=nonstopmode IST_jair_submission.tex
```

Each step exits non-zero when it fails. `tex_promote.py` asserts the number of
display equations it promoted and refuses to renumber them. `tex_bibliography.py`
carries the forty-three entries across verbatim rather than parsing them into
fields, and requires that the multiset of citation numbers is unchanged.
`tex_figures.py` replaces each caption with a figure environment carrying the
vector PDF the script draws, and keeps the paper's numbering: figures 3 and 4
appear in the document in the order 4, 3, so numbering by position would swap
them and every "see Figure 3" would point at the other one. `tex_equations.py`
compares every equation against the document it came from, and is run last so
that it sees the file that is committed.

The two checkers also run on the committed `IST_body_v4_74.tex` on their own:

```
python3 audit/tools/tex_equations.py paper/intelligence_space_v4_74.docx latex/IST_body_v4_74.tex
python3 audit/tools/tex_bibliography.py paper/intelligence_space_v4_74.docx latex/IST_body_v4_74.tex --check
python3 audit/tools/tex_figures.py paper/intelligence_space_v4_74.docx latex/IST_body_v4_74.tex --check
```

All three need only Python.

The body carries the paper's version in its name, so that a wrapper built
against v4.74 cannot be compiled against a v4.75 body without the mismatch
being visible in the `\\input` line.

`IST_body_v4_74.tex` is generated, and it is committed anyway. The figures are not, and
the difference is worth stating: regenerating a figure needs Python, which
everyone has, while regenerating this needs pandoc and a TeX installation,
which the author does not. Checking it needs only Python --
`tex_equations.py` reads the `.docx` and the `.tex` and compares them. A
conversion that cannot be audited without the toolchain that produced it is not
an audited conversion, so the file that is under audit is present.

## State

The commands above run clean: eighty-eight equations promoted, eighty-five
agreeing atom for atom, three whose notation differs and whose content is
recorded in `INSPECTED` after being read, none unverified; forty-three
reference entries carried across unchanged and in order, with all seventy-six
citation instances still pointing where they did; six captions carried across
verbatim, each with the vector figure its script draws and the number the paper
gives it; and pdfLaTeX exiting zero with no errors and no undefined references
over seventy-one pages.

## Not done

- **The class is an approximation.** `IST_jair_submission.tex` uses `acmsmall`, which is the
  nearest thing to hand. JAIR's Author Kit is the actual target and has not
  been applied.
- **The front matter is a placeholder.** Title, author and abstract are set in
  `IST_jair_submission.tex` by hand; the abstract is the word "Placeholder".
- **The bibliography is `thebibliography`, not BibTeX.** The entries are
  carried verbatim into `\bibitem`, which is exactly checkable and keeps the
  numbering, but it is not the structured `ACM-Reference-Format` a publisher
  wants for production. That conversion parses each entry into fields, which is
  forty-three more transcriptions, and it is worth doing once the paper is
  accepted rather than before it is read.
- **Cross references are text.** "Section 7.1", "Theorem 3" and "Equation (30)"
  are written out rather than resolved through `\ref`. The equation labels
  exist -- `\eqref{eq:30}` resolves -- but nothing uses them yet.
