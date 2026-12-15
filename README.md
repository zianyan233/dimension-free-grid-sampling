# Sharp grid-size dependence in dimension-free polynomial sampling

Yuanhongde Wang · [zianyan233](https://github.com/zianyan233) · 15 December 2026 · math.FA · [ORCID](https://orcid.org/0009-0002-0915-1481)

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Published question](TARGET.md) · [Referee report](REVIEW.md) · [Verification record](STATUS.md)

How much can a polynomial grow between grid points? Let $f$ be an analytic polynomial in any number $n$ of variables, of total degree at most $d$ and degree at most $K-1$ in each variable. Write $\Omega_K$ for the $K$th roots of unity. For $K\ge2$, let $B_K$ be the least base such that

$$
\|f\|_{\mathbb D^n} \le B_K^d \|f\|_{\Omega_K^n}
$$

for every $n$ and $d$, with uniform norms on the closed polydisk and the sampling grid.

**The sharp dependence is $B_K^K\asymp K/\log K$.** Equivalently,

$$
B_K=1+\frac{\log K-\log\log K+O(1)}{K}.
$$

For products of arbitrary $K$-point sets in the disk with pairwise separation at least $\eta$ within each coordinate, the worst-case base has order $1/(\eta\sqrt K)$. The estimates give the optimal growth rates of the exponential bases in [Theorem 1 and Question 1 of Becker, Klein, Slote, Volberg and Zhang](https://doi.org/10.1007/s00222-024-01306-9), *Inventiones mathematicae* **239** (2025), 469–503. This repository contains an independent preprint.

## Proof idea

The upper bound uses a probability distribution on each coordinate grid. The distributions depend on a single point $s$ of the unit circle. Multiplying each moment of order $k$ by $s^k$ makes it a polynomial in $s$. At a suitable interior point $r$ it equals the desired moment scaled by $r^k$. Applying the maximum modulus principle once to a product expectation costs $r^{-d}$ in any dimension.

For the lower bound, rotate the grid so that $x_i^K=-1$. Then $x_i^{K-1}=-\overline{x_i}$. A geometric sum in the mean of the variables cancels against the average of these high powers. Replacing the $i$th variable by one inside the corresponding mean keeps its degree within the cap. This gives a norm ratio approaching $m$ or larger at degree $K+m-2$ for each $1\le m\le K$.

## Reproduce the checks

Run from the repository root with Bash, Python 3.10 or later, Lean via Elan, and pdfLaTeX.

```bash
set -euo pipefail
python3 -B verification/verify.py | diff -u verification/verify.log -
./lean/locked-build.sh 2>&1 | tee lean/build.log
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The [Python verifier](verification/verify.py) uses only the standard library. It checks the Laurent coefficients symbolically for selected orders, expands the lower-bound polynomial, and constructs interpolation weights on nonsymmetric complex and real grids. All comparisons are exact. A successful comparison with [the saved output](verification/verify.log) prints no differences.

The [build wrapper](lean/locked-build.sh) acquires the shared directory lock before invoking Lake. The manifest pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. The first run needs the dependencies or a populated local cache.

| Checked in [Lean](lean/GridBounds.lean) | Scope |
| --- | --- |
| `transfer` | Product expectation and maximum modulus for differentiable scaled moments |
| `positive`, `cyclic_upper` | Sign estimate, finite Fourier inversion and cyclic bound for all torus targets given the defining primitive-root conditions |
| `diagonal`, `grid_bound` | Exact target value and the uniform grid estimate for the rotated witness |
| `reflection_cancel` | The complex correction equation for arbitrary separated sets |

The [axiom audit](lean/build.log) reports only `propext`, `Classical.choice` and `Quot.sound`. The paper supplies the passage from torus to polydisk, choice of primitive generator, witness degree count and rotation, limits and asymptotics, the remaining separated-set arguments and the fixed-degree refinement. The [independent AI review](REVIEW.md) covers the mathematical argument.

## Citation and license

See [CITATION.cff](CITATION.cff) for attribution and [LICENSE](LICENSE) for the MIT license.
