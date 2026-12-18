# Notes on the mathematical checks

These are AI-assisted internal checks of the proof of Theorem 1. They provide no independent human referee endorsement.

## Uniform estimate and comparison

The two pieces of the lex segment in Lemma 2 have extension-density ratios bounded by $r(r-1)/(N(N-1))$ and $r(r-2)/(N(N-2))$. Both are strictly smaller than $(r/N)^2$. The disjoint triple used in the third inequality exists because $m=N+r\ge3r$. In the contradiction argument, $W_0>0$ forces $w>0$, so $w_*>0$ and the denominator involving $Z$ is positive. Positivity of that denominator is established before clearing it.

For the three polynomial signs, the JavaScript calculation reconstructs power coefficients from forward differences. The separate Python calculation expands first in $r,N$ and then substitutes $r=3+x$, $N=b/h$ into each monomial. It multiplies a term $r^iN^j$ by $h^d$ after substitution to obtain $(3+x)^i b^j h^{d-j}$. This route avoids the homogenized evaluation and interpolation used in the paper. Both programs use the same mathematical expressions to be checked.

In Lemma 3 the next coordinate is chosen under the uniform distribution at the current prescription. The induction stops when no point remains to be chosen or every remaining point is selected by the comparison law. No conditional probability is needed on an impossible branch.

## Path counts and shifts

For Lemma 5 the indices $-1$ and $-2$ represent the polynomials $1$ and $0$ respectively. If the second numerator term vanishes, discarding the second denominator term is valid because the first numerator term is positive in the nontrivial case. The recovery count distinguishes unblocked and fully blocked endpoint configurations. Its weights bound the number of preimages of each output.

A useful test for Section 5 has leg lengths $(3,3,2,2,2,2,2)$ and rank three. Distinguish the first leg. On the second leg the two selected positions each occur 84 times among sets avoiding the hub before the final shift. After the shift these counts are 85 and 84. The total counts, 91 and 84, do not change. The symmetry argument uses the earlier hub status, and the published proof specifies this point.

The other tests cover an all-even spider, a distinguished leg of length one and a path. They give finite checks on the indexing in the proof. For the reversal argument, the key fact is that all pure subsets of the selected positions survive the shifts. The disjointness graph on their tails connects the choices of orientation. An untouched common point needs no such argument.

## Limits

The computations verify a finite algebraic certificate and selected combinatorial examples. They do not formalize the shadow, spectral, conditional comparison, or shift-reversal arguments. Those arguments are given in the paper.
