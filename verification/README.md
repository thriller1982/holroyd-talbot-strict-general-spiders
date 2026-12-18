# Reproducing the calculations

Use Python 3.10 or later and Node.js 18 or later. No third-party packages are needed. Run from the repository root.

```sh
python -B verification/verify_all.py
```

The runner exits unsuccessfully on a mismatch. The [reference output](reference-output.txt) records a run with CPython 3.14.5 and Node.js 24.16.0. You can also run each calculation directly.

| Command | What it checks |
| --- | --- |
| `node verification/verify_coefficients.js` | Reproduces the integer interpolation in Section 1. Node may append `n` to a BigInt. |
| `python -B verification/verify_coefficients.py` | Expands sparse polynomials in the two original variables, then substitutes into their monomials using the binomial theorem. |
| `python -B verification/verify_traces.py` | Enumerates independent triples on four spiders, applies the shifts and checks the resulting counts and probability inequalities. |

The four columns in the arithmetic output are the parameter range, polynomial number, number of nonzero coefficients and least nonzero coefficient. Both implementations also require a positive constant term and no negative coefficient. Only the JavaScript block is needed to reproduce the certificate in the paper. Its integer samples recover all coefficients by a degree bound, so this check covers the algebraic sign claim for the entire parameter domain.

The trace tests are illustrative. Their output gives the number of partial prescriptions with at most three hits and the number of conditional comparisons with a positive denominator and at least one selection left. See [the notes](VERIFICATION-NOTES.md) for the distinction between the two kinds of checks.
