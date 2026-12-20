# The Strict Holroyd–Talbot Theorem for Spiders

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · Preprint v1.1.0 · 18 December 2026

[Read the paper (PDF, 17 pages)](LaTeX/StrictHolroydTalbotSpiders.pdf) · [LaTeX source](LaTeX/StrictHolroydTalbotSpiders.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25373264) · [Release files](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/releases/tag/v1.1.0)

**New in v1.1.0** · [Lean 4 proof](Lean/README.md) · [Formal statements](Lean/Challenge.lean) · [Proof entry point](Lean/Solution.lean) · [First edition](https://doi.org/10.5281/zenodo.25365550)

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000205.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000205&version=1)

The Lean proof at [`f68e3b163b25`](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/commit/f68e3b163b25fbb1ad50b896eb7113090d089dbf) was registered on 19 December 2026 as [PALOMAR-2026-12-19-000205, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000205&version=1). The entry includes both formal statements, the verification results and the automated review.

## The result

Take any spider $T$ formed by joining paths of arbitrary positive lengths at a common endpoint. Paths are included. Write $\mu(T)$ for the minimum size of an inclusion-maximal independent set.

For $2r<\mu(T)$, the paper gives a proof that every largest intersecting family of independent $r$-sets is a full star. For some vertex $v$, the family consists of **all** independent $r$-sets containing $v$. Different vertices may attain the same maximum star size. The paper makes no equality claim when $2r=\mu(T)$.

The [earlier spider preprint](https://doi.org/10.5281/zenodo.24993414) addresses the size bound up to and including the boundary. The [tree preprint](https://doi.org/10.5281/zenodo.25363673) addresses a size bound on a larger class of trees. The argument here is self-contained. The companion Lean proof reuses the earlier spider development for the graph model and size bound. It establishes the strict equality classification in this repository.

## Reading the proof

| Section | Pages | Main question |
| --- | --- | --- |
| Theorem and outline | 1–2 | What does equality force? |
| 1. Uniform estimate | 2–7 | How much of a star must be missing if a family contains sets outside it? |
| 2. Comparison with the uniform layer | 8–9 | How does this estimate pass to random sets with bounded conditional inclusion probabilities? |
| 3. Path coefficients | 9–11 | Which bounds hold after prescribing an arbitrary partial trace? |
| 4–5. Shifts and counting | 12–15 | Which vertices carry the intersections and what is their joint law? |
| 6. Equality | 15–16 | Why does a common point survive reversal of the shifts? |

## Check the theorem in Lean

Install [Elan](https://lean-lang.org/install/) and run the following commands from the repository root. The first run downloads the pinned toolchain and dependencies.

```sh
cd Lean
lake exe cache get
lake build Solution StrictStage Challenge
lake env lean -DwarningAsError=true Solution.lean
```

The formalization proves the result for any preferred leaf. Choose a shortest odd leg when there is one, and a longest even leg otherwise. The equality statement allows the common vertex to be any center attaining the maximum. See the [theorem correspondence and build notes](Lean/README.md). Two intentional proof holes occur in the separate challenge statement. The proof does not import it.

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

The [release](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/releases/tag/v1.1.0) provides the PDF, TeX, a complete ZIP with the Lean project, a verification report and an external SHA-256 manifest. The [v1.1.0 manifest](https://github.com/thriller1982/holroyd-talbot-strict-general-spiders/blob/v1.1.0/SHA256SUMS.txt) covers the files inside the release ZIP except the manifest itself. For the current checkout, use [SHA256SUMS.txt](SHA256SUMS.txt). PDF hashes may change when rebuilding with different timestamps or TeX installations.

## Scope of verification

OpenAI ChatGPT/Codex was used extensively to develop the argument, draft and edit the paper, prepare the checks, review references and perform internal mathematical reviews. The [problem statement](problem-statement.txt) reproduces the mathematical part of the research prompt. The operational instructions and local path have been omitted.

The internal reviews were AI-assisted. The preprint has not undergone external peer review. Lean checks the formal theorem. The JavaScript and Python checks cover the finite claims described in their guide.

## Citation and licenses

Liu, Qingyong (2026). *The Strict Holroyd–Talbot Theorem for Spiders* (v1.1.0) [Preprint]. Zenodo. [10.5281/zenodo.25373264](https://doi.org/10.5281/zenodo.25373264).

[Citation metadata](CITATION.cff) · [Paper and documentation, CC BY 4.0](docs/paper-rights.md) · [Lean and verification code, MIT](LICENSE)
