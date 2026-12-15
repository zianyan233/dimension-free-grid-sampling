STATUS: SOLVED

# Sharp grid-size dependence in dimension-free polynomial sampling

Suggested repository slug `dimension-free-grid-sampling` · 15 December 2026 · Yuanhongde Wang

## Published question

L. Becker, O. Klein, J. Slote, A. Volberg and H. Zhang,
[Dimension-free discretizations of the uniform norm by small product sets](https://doi.org/10.1007/s00222-024-01306-9),
*Inventiones mathematicae* **239** (2025), 469–503,
[§2, Question 1, p. 475](https://link.springer.com/content/pdf/10.1007/s00222-024-01306-9.pdf#page=7).
See [TARGET.md](TARGET.md) for the statement and the search through 15 December 2026.
The venue applies to the source question. This solution is an independent preprint.

## Conclusion

Theorem 1 of the source writes the constant as a base to the power of the total degree $d$.
For every $K\ge2$, the least such base $B_K$ on products of the $K$th roots of unity satisfies

$$
\max_{1\le m\le K} m^{1/(K+m-2)} \le B_K\le r_K^{-1},
\qquad 16r_K^K=1-r_K,\quad 0<r_K<1.
$$

In particular $B_K^K\asymp K/\log K$ and $K\log B_K=\log K-\log\log K+O(1)$.
Over all products of $K$-point sets in the closed disk with minimum separation $\eta$,
the least uniform base satisfies

$$
\max\{1,1/(\eta\sqrt K)\}\le B(K,\eta)\le 2560/(\eta\sqrt K).
$$

These are sharp asymptotic dependences. The results retain the full degree caps and all dimensions.
Exact finite-$K$ optima are not claimed. The [paper](paper/main.pdf) also treats fixed $d$ with $K\ge10d$.

## Verification

- [Independent AI referee report](REVIEW.md) accepts the mathematical proof with no unresolved gaps.
- [Python](verification/verify.py) uses exact integer and rational arithmetic, including Gaussian rationals. The [log](verification/verify.log) covers 933 cyclic moments, six bound checks, five witness expansions and four separated grids.
- [Lean 4.33.1 and Mathlib](lean/GridBounds.lean) check the analytic transfer, cyclic upper bound on the torus for a primitive generator, lower witness estimates and the separated-grid correction identity. The [locked build](lean/build.log) completed with zero errors and no proof placeholders. Each of six audited results depends only on `propext`, `Classical.choice` and `Quot.sound`. The remaining proof steps are identified in [README.md](README.md).

Run in Bash at the repository root.

```bash
set -euo pipefail
python3 -B verification/verify.py | diff -u verification/verify.log -
./lean/locked-build.sh 2>&1 | tee lean/build.log
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

No publication or external submission was made.
