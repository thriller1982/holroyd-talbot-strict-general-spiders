# The Strict Holroyd–Talbot Theorem for Spiders

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · Preprint v1.0.0 · 18 December 2026

[Read the paper (PDF, 17 pages)](LaTeX/StrictHolroydTalbotSpiders.pdf) · [LaTeX source](LaTeX/StrictHolroydTalbotSpiders.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25365550) · [Release files](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/releases/tag/v1.0.0)

## The result

Take any spider $T$ formed by joining paths of arbitrary positive lengths at a common endpoint. Paths are included. Write $\mu(T)$ for the minimum size of an inclusion-maximal independent set.

For $2r<\mu(T)$, the paper gives a proof that every largest intersecting family of independent $r$-sets is a full star. For some vertex $v$, the family consists of **all** independent $r$-sets containing $v$. The choice of $v$ need not be unique. The paper makes no equality claim when $2r=\mu(T)$.

The [earlier spider preprint](https://doi.org/10.5281/zenodo.24993414) addresses the size bound up to and including the boundary. The [tree preprint](https://doi.org/10.5281/zenodo.25363673) addresses a size bound on a larger class of trees. The argument here is self-contained. The Lean verification accompanying the earlier spider work covers the earlier result only.

## Reading the proof

| Section | Pages | Main question |
| --- | --- | --- |
| Theorem and outline | 1–2 | What does equality force? |
| 1. Uniform estimate | 2–7 | How much of a star must be missing if a family contains sets outside it? |
| 2. Comparison with the uniform layer | 8–9 | How does this estimate pass to random sets with bounded conditional inclusion probabilities? |
| 3. Path coefficients | 9–11 | Which bounds hold after prescribing an arbitrary partial trace? |
| 4–5. Shifts and counting | 12–15 | Which vertices carry the intersections and what is their joint law? |
| 6. Equality | 15–16 | Why does a common point survive reversal of the shifts? |

## Reproduce the finite checks

From the repository root or the extracted release ZIP, with Python 3.10+ and Node.js 18+ on the path, run

```sh
python -B verification/verify_all.py
```

No external packages are required. The runner compares the JavaScript file with the code printed in the manuscript, checks its six rows against direct polynomial expansion in Python, and runs four small examples of the trace calculation. See the [verification guide](verification/README.md), [mathematical checks](verification/VERIFICATION-NOTES.md) and [reference output](verification/reference-output.txt).

To build the paper, change into `LaTeX` and run the following command twice or until the cross-references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode StrictHolroydTalbotSpiders.tex
```

The [release](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/releases/tag/v1.0.0) provides the PDF, TeX, a complete ZIP and an external SHA-256 manifest. The [manifest in this repository](SHA256SUMS.txt) covers the files inside the ZIP except the manifest itself. PDF hashes may change when rebuilding with different timestamps or TeX installations.

## Scope of verification

OpenAI ChatGPT/Codex was used extensively to develop the argument, draft and edit the paper, prepare the checks, review references and perform internal mathematical reviews. The [problem statement](problem-statement.txt) reproduces the mathematical part of the research prompt. The operational instructions and local path have been omitted.

The internal reviews were AI-assisted. There has been no external peer review or Lean formalization of this strict theorem. The programs check the stated finite claims. The mathematical deductions that connect those claims to the theorem require separate review.

## Citation and licenses

Liu, Qingyong (2026). *The Strict Holroyd–Talbot Theorem for Spiders* (v1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.25365550](https://doi.org/10.5281/zenodo.25365550).

[Citation metadata](CITATION.cff) · [Paper and documentation, CC BY 4.0](LICENSE-DOCS.md) · [Verification code, MIT](LICENSE)
