# Sharp grid-size dependence in dimension-free polynomial sampling

Yuanhongde Wang · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · 15 December 2026 · Independent preprint

[Preprint PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Original question](TARGET.md) · [Independent AI-assisted review](REVIEW.md) · [Verification record](STATUS.md)

For $K\ge 2$, let $B_K$ be the least dimension-independent exponential base in
$\|f\|_{\mathbb D^n}\le B_K^d\|f\|_{\Omega_K^n}$ for analytic polynomials of total degree at most $d$ and individual degree at most $K-1$. The paper proves
\[
B_K^K\asymp \frac{K}{\log K},
\qquad
K\log B_K=\log K-\log\log K+O(1).
\]
For arbitrary products of $K$-point subsets of the closed disk with minimum separation at least $\eta$ in each coordinate, the worst-case base has sharp order $1/(\eta\sqrt K)$ in the feasible range. These are sharp asymptotic orders, not exact finite-$K$ optima.

This addresses [Becker, Klein, Slote, Volberg and Zhang, Question 1 in §2, p. 475](https://link.springer.com/content/pdf/10.1007/s00222-024-01306-9.pdf#page=7) of *Inventiones mathematicae* **239** (2025), 469–503, about the base in Theorem 1, equation (1.7). It does not address the separate Bohnenblust–Hille Question 2. The journal is the source of the question; this work is an independent preprint, not a publication in that journal.

## What Lean checks

The six original declarations, exactly as audited:

| Declaration | Scope |
| --- | --- |
| `GridBounds.transfer` | Probability transfer for arbitrary complex-differentiable scaled moments and simultaneous probability representations, using the disc bound. |
| `GridBounds.positive` | Sign of the corrected finite geometric tail under its stated smallness condition. |
| `GridBounds.cyclic_upper` | Cyclic upper bound for arbitrary torus targets given the stated primitive-generator, degree, and radius conditions. |
| `GridBounds.diagonal` | The witness's exact value $2m$ at the all-ones point. |
| `GridBounds.grid_bound` | The witness estimate $2+2m^2/n$ at points on the half-rotated cyclic grid, satisfying $x_i^K=-1$. |
| `GridBounds.reflection_cancel` | The frequency-one correction identity for the separated-product construction. |

Nineteen proof modules and the dedicated `Probe.lean` containing the six original axiom queries passed a clean serial Lean 4.33.1 build, with all six axiom reports restricted to `propext`, `Classical.choice` and `Quot.sound`. See [the portable receipt](lean/verification-receipt.json) and [exact axiom log](lean/axioms.log). The transfer uses a finite dyadic contour proof of the disc bound; it does not restrict the moment functions to polynomials.

The **paper**, not these Lean declarations, supplies the degree bookkeeping and rotation of the lower-bound polynomial, the $n\to\infty$ passage, the product/Fekete argument, existence of the chosen cyclic generator and the torus-to-polydisk passage, the $K$-asymptotic analysis, the remaining separated-set construction and its bounds, and the fixed-degree refinement. In particular the cyclic lower-bound proof uses the witness at degree
$d_*=K+\lfloor K/\log K\rfloor-2$ (taking $m=\lfloor K/\log K\rfloor$), not a degree-$K$ witness.

## Reproduce

The Python verifier uses exact integers and rational arithmetic. Lean is pinned to v4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The Lean script requires Elan/Lake and the pinned dependencies, or a populated local cache; it builds the local proof modules serially in a temporary directory.

```bash
set -euo pipefail
python3 -B verification/verify.py | diff -u verification/verify.log -
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The preprint PDF, TeX, and exact Python verifier are unchanged from the pinned source. See [input provenance](verification/pinned-inputs.json), [citation information](CITATION.cff), and the [MIT license](LICENSE). AI tools assisted research, writing, formalization, and review; the review is not external peer review.
