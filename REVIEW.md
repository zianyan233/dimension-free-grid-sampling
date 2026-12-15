# Independent mathematical referee report

15 December 2026 · Independent AI referee · Review of **Sharp grid-size dependence in dimension-free polynomial sampling**, in `paper/main.tex`

**Verdict — accept the mathematical argument.** I found no unresolved proof gaps. I checked the source and rederived the estimates independently of the numerical checks and Lean development. This report concerns mathematical correctness and scope. It makes no certification of bibliographic priority or of the coverage of the formalization.

## Which constant is being optimized?

I compared `TARGET.md` with [Theorem 1, equations (1.6)–(1.8), p. 472](https://link.springer.com/content/pdf/10.1007/s00222-024-01306-9.pdf#page=4) and [Question 1 and the paragraph preceding it, p. 475](https://link.springer.com/content/pdf/10.1007/s00222-024-01306-9.pdf#page=7) of Becker, Klein, Slote, Volberg and Zhang, *Inventiones mathematicae* **239**, 469–503. The [publisher's HTML](https://link.springer.com/article/10.1007/s00222-024-01306-9) agrees. The theorem specifies a constant of the form $C(K,\eta)^d$. The example before the question discusses a base $D(K)$ raised to $d$ on the cyclic product. I therefore read optimal dependence as sharp asymptotic dependence of the least such base uniformly over dimension and degree. The manuscript addresses both that cyclic example and the worst case over the separated products in the theorem. The cyclic result determines even the leading equivalent $B_K-1\sim(\log K)/K$ and the second term in $K\log B_K$.

The paper does not compute exact finite-$K$ extrema or the optimal ratio for every simultaneous choice of $d$ and $K$. These stronger tasks are distinct from determining the dependence of the base specified in Theorem 1. In particular, a lower estimate on $B_K$ does not give the same lower estimate on $C_K(d)^{1/d}$ for every $d$.

Equation (1.8) gives the stated upper bounds on total and individual degrees. A nonzero admissible polynomial cannot vanish on the entire product, by univariate interpolation successively in each coordinate. The norm ratios are thus defined. Products in disjoint variables multiply both norms exactly and preserve the individual degree cap. For fixed $q\ge1$, writing $d=hq+j$ with $0\le j<q$ gives $C_K(d)\ge C_K(q)^h$ by taking suprema. Passing to the lower limit of the $d$th roots and then taking the supremum over $q$ proves the asserted limit, including when the maximizing example is only approached. The upper estimates below establish finiteness. Degree zero costs one.

## Moment transfer and the cyclic upper bound

I checked two possible obstructions to the transfer. The probability vectors must work simultaneously for all exponents within each coordinate, and a pole at zero would invalidate maximum modulus. Both constructions provide a single vector per coordinate and boundary point. Each scaled moment $H_{i,k}$ extends as a polynomial, and $d-|\alpha|\ge0$. Consequently the polynomial $F$ in the manuscript has boundary values $s^d\mathbb E[f]$ for the product distribution. It takes the value $r^d f(z)$ at $r$. This proves the estimate by maximum modulus, followed by the coordinatewise maximum principle for the polydisk. No bound on the degree of $F$ or interior positivity of the probabilities is required.

For the cyclic sign estimate I get $|u|=r$, $|u^K|=|v|=b$ and $0<D=|1-u|\le2$. Subtracting $(1-v)T(u)$ from $u/(1-u)$ gives numerator $u^K+v(u-u^K)$ over $1-u$. Its numerator has modulus at most $b+b(r+b)\le3b$. Relative to $1-r^2$, the two losses in $K(1-b^2)D^2p_\xi$ are bounded by $4b^2$ and $12b$. Their sum is at most $16b\le1-r\le1-r^2$. All factors removed from the left are positive.

The nonconstant terms have zero mass by root orthogonality. On multiplying by $\xi^k$ for $1\le k<K$, the direct sum selects $j=k$ and the conjugate sum selects $j=K-k$. On the unit circle $\bar s=s^{-1}$, so the reflected contribution after scaling has factor $s^k s^{K-k}(1-bs^{-K})=s^K-b$. This computation includes $2k=K$, even $K=2$, since the two contributions belong to different summands. At $s=r$ the reflected term vanishes and the direct multiplier $1-br^K$ equals the denominator $1-b^2$. Order zero uses the mass identity. The defining function $16r^K+r$ increases strictly from zero to 17, so the admissible endpoint $r_K$ exists and is unique.

## Cyclic lower bound and asymptotics

The rotation is applied to the variables of an analytic polynomial. Complex conjugation of variables is used only in evaluating it on the grid. The omission of $x_i$ in $w_i$ is essential. It bounds the degree in $x_i$ of the corresponding summand by $K-1$, and every other exponent by $m-1\le K-1$. The sum of the degrees is at most $K+m-2$ per monomial, including at $m=1$ and $m=K$. Evaluation at all $y_i=\zeta$ gives $2m$.

On the rotated grid $x_i^K=-1$ and $|x_i|=1$. Replacing the $G_m(w_i)$ by $G_m(w)$ gives $(1-\bar w)G_m(w)$, whose modulus equals $|1-w^m|$ even at $w=1$. The error is bounded by $(2/n)\sum_{j=0}^{m-1}j=m(m-1)/n$ after averaging. This is smaller than the stated allowance. The ratio is at least $2m/(2+m(m-1)/n)$, so taking the supremum over finite $n$ proves the claimed lower bound. No bound on $n$ is imposed in the source. The univariate comparison also checks out. Each cardinal Lagrange function on the circle is bounded by $\min(1,2/(K|z-\xi|))$ away from its node and by one at the node. Apart from a closest node the ordered distances are bounded below by a constant times the rank divided by $K$, giving a harmonic sum.

For $L=\log K$ and $m=\lfloor K/L\rfloor$ the numerator $\log m$ is $L-\log L+O(L/K)$ and $(K+m-2)/K=1+1/L+O(1/K)$. Division gives the lower estimate $L-\log L-1+o(1)$ for $K\log B_K$. For $t=L-\log L+\log64$ the upper construction has $16r^K=L/(4K)\le t/(2K)\le1-e^{-t/K}$ for large $K$. This gives the matching upper estimate to additive $O(1)$. The error when linearizing the exponential for $B_K$ is $O(L^2/K^2)=o(1/K)$. The finite remaining $K\ge2$ have positive finite bounds. These arguments justify both asymptotic statements.

## Separated sets

**Averaged Lagrange weights.** Packing the radius-$\eta/2$ disks gives $\eta\sqrt K\le2+\eta\le4$, so $A\ge20$. Local packing counts the central node and $j$ neighbors. The weaker numerical constant $1/5$ follows from

$$
\frac{\sqrt{j+1}-1}{2\sqrt j}
=\frac{1}{2(\sqrt{1+1/j}+1/\sqrt j)}
\ge\frac1{2(\sqrt2+1)}>\frac15 .
$$

Each subset interpolates all orders through $m$ exactly, and extension by zero preserves these identities under averaging. Given inclusion of $\xi$, the remaining $m$ points form a uniform subset of the other $K-1$. Each numerator factor in the Lagrange weight has modulus at most two. Taking absolute values before averaging bounds the conditional mean by the normalized elementary symmetric sum of the $2/D_j$. Pairwise averaging increases or preserves this sum, since the coefficient of the pair product is nonnegative and all other terms depend only on their sum or neither entry. Each averaging of the extremes drops the sum of squares by half the squared range. The range thus tends to zero, proving the mean bound by continuity. One entry and $m=1$ cause no exception. Since $\sum_{j=1}^{K-1}j^{-1/2}\le2\sqrt{K-1}$, the arithmetic mean is at most $20/(\eta\sqrt{K-1})\le40/(\eta\sqrt K)$. The probability of inclusion is $(m+1)/K$, giving $A^m/K$ by $m+1\le2^m$. At $m=0$ the weights are exactly $1/K$.

**Reflection and absence of poles.** Each difference $\delta_m$ annihilates orders $0,\ldots,m-1$. The vectors $E$ and $a$ have mass zero. Substitution gives $a+r^2\bar a=-E$, hence $p(r)=\lambda_{K-1}+E+a+r^2\bar a=\lambda_{K-1}$. The correction changes only frequency one, for which cancellation is needed only at order zero. Conjugate vectors on the positive frequencies need no moment cancellation. Thus every negative power in $s^k\sum_\xi p_\xi(s)\xi^k$ has zero coefficient, including for nonsymmetric sets of nodes.

On the boundary the paired terms are real. With $rA=1/32$ I get $S\le(2/K)\sum_{m\ge1}32^{-m}=2/(31K)$, $\|E\|_\infty\le rS$ and $\|a\|_\infty\le rS/(1-r^2)$. The variation from $1/K$ is at most $4/(31K(1-r^2))<1/K$. The mass is one. The same $r$ works for all factors, giving the base $32A=2560/(\eta\sqrt K)$ with no dimension cost.

**Sharpness and the separation quantifier.** For $\eta\sqrt K\le1$ the indicated square grid has enough nodes and radius $\eta(\lceil\sqrt K\rceil-1)/\sqrt2\le\eta\sqrt K$. Choosing a neighboring pair realizes separation exactly. Even the test $f(x)=x^{K-1}$ gives the lower bound after taking the $(K-1)$st root. For $\eta\sqrt K>1$ every admissible norm ratio is at least one. More generally the exact-minimum and at-least-minimum formulations have identical worst-case constants. For any feasible product one can append an unused coordinate with a $K$-point set scaled down to have minimum distance exactly $\eta$. Neither norm changes. This also explains why the worst-case result cannot be applied as a lower bound for each particular product.

## Additional fixed-degree proposition

For $1\le d\le K/10$ the normalized polynomial obeys $\|f\|_{R\mathbb D^n}\le R^d$ by evaluating the polynomial $s^df(x/s)$ at $1/R$. Therefore the entire function $g$ has modulus at most $e$ on every disk of radius $K/(\pi d)$ centered on the real line. The Cauchy bound on $g''$ is $2e(\pi d/K)^2$. The real part has a maximum at zero, and integration twice gives $\Re g(1)\ge1-e(\pi d/K)^2$. This number is positive, so inversion gives an upper bound of $e\pi^2(d/K)^2/(1-e\pi^2/100)$ on $C_K(d)-1$.

For the rotated geometric sum, $N=d+1\le K/5$. On the outer range $\sin(|t|/2)\ge\sin(\pi/N)\ge2/N$. On the inner range the logarithmic derivative has the claimed sign because $\sin x\cos x-x<0$ for $0<x<\pi$. The inequality $1-\cos x\ge2x^2/\pi^2$ applies to all differences at $t=\pi/K$, and $\sum_{a,b}(a-b)^2=N^2(N^2-1)/6$. The resulting deficit $u=(N^2-1)/(3K^2)$ is below $3/4$, so the outer range also has squared modulus at most $1-u$. Inverting the sample norm gives $C_K(d)-1\ge(1-u)^{-1/2}-1\ge u/2\ge d^2/(6K^2)$. This completes the check of the additional proposition.

**Unresolved mathematical gaps — none found.**
