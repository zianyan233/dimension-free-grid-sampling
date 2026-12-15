#!/usr/bin/env python3
"""Exact regression checks for the paper. Standard library only, no tolerances."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are enabled.")


def clean(coeffs):
    return {key: val for key, val in coeffs.items() if val}


def check_kernel(K):
    # Formal monomials r^i z^j s^h xi^a. On the boundary conjugation
    # negates the last three exponents. Clear K*(1-r^(2K)).
    kernel = defaultdict(int)
    kernel[0, 0, 0, 0] += 1
    kernel[2*K, 0, 0, 0] -= 1
    for l in range(1, K):
        for sign in (1, -1):
            kernel[l, sign*l, -sign*l, -sign*l] += 1
            kernel[l+K, sign*l, sign*(K-l), -sign*l] -= 1
    # Independent geometric-tail check after multiplication by (1-u).
    tail = defaultdict(int)
    for l in range(1, K):
        for step, c in ((0, 1), (1, -1)):
            tail[l+step, 0] += c
            tail[l+step, 1] -= c
    assert clean(tail) == {(1, 0): 1, (K, 0): -1, (1, 1): -1, (K, 1): 1}
    for k in range(K):
        # Average xi^(a+k) over the K-th roots, and multiply by s^k.
        H = defaultdict(int)
        for (i, j, h, a), c in kernel.items():
            if (a+k) % K == 0:
                H[i, j, h+k] += c
        H = clean(H)
        assert min(h for _, _, h in H) >= 0
        expected = {(0, 0, 0): 1, (2*K, 0, 0): -1} if k == 0 else {
            (k, k, 0): 1, (k+K, k, K): -1,
            (K-k, k-K, K): 1, (2*K-k, k-K, 0): -1,
        }
        assert H == expected
        at_r = defaultdict(int)
        for (i, j, h), c in H.items():
            at_r[i+h, j] += c
        assert clean(at_r) == {(k, k): 1, (2*K+k, k): -1}


def check_bounds(K, m, r):
    # The exact lower witness and the sufficient upper base must be compatible.
    b = r**K
    assert 0 < r < 1 and 0 < 16*b <= 1-r
    assert 1-r**2 - 4*b**2 - 12*b >= 0
    assert 1 <= m <= K and m*r**(K+m-2) <= 1


def compositions(j, n):
    if n == 1:
        yield (j,)
    else:
        for a in range(j+1):
            for row in compositions(j-a, n-1):
                yield (a,) + row


def check_witness(K, m, n):
    # Expand P in rational monomial coefficients, including the constant
    # replacement in w_i. Compare the grid error with a coefficient 1-norm.
    P, ideal = defaultdict(Q), defaultdict(Q)
    for j in range(m):
        for alpha in compositions(j, n):
            c = Q(factorial(j), n**j * prod(factorial(t) for t in alpha))
            P[alpha] += c
            ideal[alpha] += c
            for i in range(n):
                a = list(alpha)
                a[i] = K-1
                P[tuple(a)] += c / n
                a[i] += alpha[i]
                ideal[tuple(a)] += c / n
    assert max(map(max, P)) < K
    assert max(map(sum, P)) <= K+m-2
    assert sum(P.values()) == 2*m
    # ideal is (1 - conjugate(w))*G_m(w) on x_i^K = -1.
    assert sum(abs(P[a]-ideal[a]) for a in set(P) | set(ideal)) <= Q(2*m*m, n)
    return len(P)


@dataclass(frozen=True)
class G:
    """Gaussian rationals."""
    x: Q
    y: Q = Q(0)

    def __bool__(self):
        return bool(self.x or self.y)

    def __add__(self, other):
        if not isinstance(other, G):
            other = G(Q(other))
        return G(self.x + other.x, self.y + other.y)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, G):
            other = G(Q(other))
        return G(self.x*other.x - self.y*other.y, self.y*other.x + self.x*other.y)

    __rmul__ = __mul__

    def bar(self):
        return G(self.x, -self.y)

    def norm2(self):
        return self.x**2 + self.y**2

    def __truediv__(self, other):
        if not isinstance(other, G):
            other = G(Q(other))
        return self * other.bar() * (Q(1) / other.norm2())

    def __pow__(self, k):
        if k < 0:
            return ONE / (self**(-k))
        return prod((self for _ in range(k)), start=ONE)


ONE, ZERO = G(Q(1)), G(Q(0))


def check_separated(Z):
    K = len(Z)
    assert K >= 2 and len(set(Z)) == K and all(x.norm2() <= 1 for x in Z)
    eta2 = min((x-y).norm2() for x, y in combinations(Z, 2))
    A2 = 80**2 / (K * eta2)
    z = G(Q(3, 5), Q(4, 5))
    assert z.norm2() == 1
    # Use a smaller rational r to stay inside Q(i).
    r = Q(1, 8192)
    assert (32*r)**2 * A2 <= 1
    lam = []
    for m in range(K):
        row = {x: ZERO for x in Z}
        for T in combinations(Z, m+1):
            for x in T:
                w = prod(((z-y)/(x-y) for y in T if y != x), start=ONE)
                row[x] += w / comb(K, m+1)
        for k in range(m+1):
            assert sum(row[x] * x**k for x in Z) == z**k
        assert all(v.norm2()*K**2 <= A2**m for v in row.values())
        lam.append(row)
    p = {}
    for x in Z:
        delta = {m: lam[m][x]-lam[m-1][x] for m in range(1, K)}
        E = sum(r**(2*m)*v.bar() for m, v in delta.items())
        a = (r**2*E.bar()-E) / (1-r**4)
        assert E + a + r**2*a.bar() == ZERO
        delta[1] += a
        row = {0: lam[0][x]}
        for m, v in delta.items():
            row[-m] = r**m*v
            row[m] = row[-m].bar()
        assert sum(c*r**j for j, c in row.items()) == lam[-1][x]
        # A rational majorant of the total oscillation valid on the full circle.
        assert sum(abs(c.x)+abs(c.y) for j, c in row.items() if j) < Q(1, K)
        p[x] = row
    for k in range(K):
        H = {j+k: sum(p[x][j]*x**k for x in Z) for j in range(1-K, K)}
        assert min(clean(H)) >= 0
        assert sum(v*r**j for j, v in H.items()) == r**k*z**k
        if not k:
            assert clean(H) == {0: ONE}
    return 2**K - 1


def main():
    orders = list(range(2, 26)) + [31, 32, 64, 97, 128, 257]
    for K in orders:
        check_kernel(K)
    print(f"Cyclic Laurent identities and specialization passed for {sum(orders)} moments")
    print("Orders", *orders)
    bounds = [(2, 2, Q(1, 5)), (5, 3, Q(2, 5)), (17, 6, Q(3, 4)),
              (64, 15, Q(9, 10)), (257, 46, Q(39, 40)), (1024, 147, Q(124, 125))]
    for K, m, r in bounds:
        check_bounds(K, m, r)
    print("Exact positivity margins and base comparisons passed for", len(bounds), "instances")
    for K, m, n in [(2, 2, 3), (3, 3, 5), (6, 5, 4), (7, 7, 3), (13, 4, 12)]:
        count = check_witness(K, m, n)
        print(f"Witness K={K} m={m} n={n} passed with {count} nonzero coefficients")
    Z = [G(Q(a, 4), Q(b, 4)) for a, b in
         [(0, 0), (3, 1), (-1, 2), (1, -2), (0, 3), (-3, -1), (2, 0), (-1, -3)]]
    for nodes in [Z[:2], Z[:5], Z, [G(Q(i, 3)) for i in range(-3, 4)]]:
        count = check_separated(nodes)
        print(f"Separated grid K={len(nodes)} passed for {count} interpolation subsets")
    print("PASS. All comparisons used exact integers or rational arithmetic.")


if __name__ == "__main__":
    main()
