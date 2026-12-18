"""Precompute rational linear exclusions for the Boolean word of a layer space.

All spectral work here uses one auxiliary integer combination of the layers.
The code uses only rational operations and univariate factorization. A graph
and its walk counts are never inputs. This independent check does not select the outputs in layers.py.
"""
from functools import reduce
from itertools import combinations, count
from math import gcd, lcm

from sympy import Matrix, zeros


def primitive(entries):
    """Clear denominators and remove common content, retaining the zero row."""
    den = lcm(*(int(v.q) for v in entries))
    nums = [int(den*v) for v in entries]
    scale = reduce(gcd, nums, 0) or 1
    return tuple(v//scale for v in nums)


def collapse(rows):
    """On bits, one integer linear equation suffices for simultaneous zeros."""
    rows = [primitive(row) for row in rows]
    base = 1 + max(sum(map(abs, row)) for row in rows)
    return tuple(sum(v*base**i for i, v in enumerate(col)) for col in zip(*rows))


def separator(layers, pairs):
    """Find simple eigenvalues and distinct unordered pair sums.

    In a joint eigenbasis all n multipliers are independent functions on the
    layer space. Along the moment curve each forbidden equality is a nonzero
    polynomial in t. Only finitely many positive integers can fail.
    """
    n = len(layers)
    for t in count(1):
        a = sum((t**i*m for i, m in enumerate(layers)), zeros(n))
        if not a.charpoly().is_sqf:
            continue
        # Matrix of X -> aX + Xa in the elementary skew-symmetric basis.
        s = Matrix([[
            int(j == l)*a[i, k] - int(j == k)*a[i, l]
            + int(i == k)*a[l, j] - int(i == l)*a[k, j]
            for k, l in pairs] for i, j in pairs])
        p = s.charpoly()
        if p.is_sqf:
            return a, s, p


def exclusions(layers, rule):
    """Return integer rows. Each must have a nonzero dot product with the word."""
    n = len(layers)
    pairs = list(combinations(range(n), 2))
    a, s, p = separator(layers, pairs)
    # Column u contains the upper triangle of [a, e_u e_u^T].
    start = Matrix([[a[i, j]*(int(u == j)-int(u == i)) for u in range(n)]
                    for i, j in pairs])
    powers = [start]
    for _ in range(1, len(pairs)):
        powers.append(s*powers[-1])
    variables = [rule[:, i].reshape(n, n) for i in range(n-2)]
    result = []
    for f, exponent in p.factor_list()[1]:
        assert exponent == 1
        # (p/f)(s) kills the other factors. One nonzero rational vector
        # in this irreducible block tests all its conjugate pairs.
        q = p.exquo(f)
        values = sum((v*m for v, m in zip(reversed(q.all_coeffs()), powers) if v),
                     zeros(len(pairs), n))
        col = next((u for u in range(n) if any(values[:, u])), None)
        if col is None:
            continue   # all pairs in this factor have disjoint supports
        x = zeros(n)
        for (i, j), v in zip(pairs, primitive(values[:, col])):
            x[i, j], x[j, i] = v, -v
        # For M linear in the word, require [M, x] != 0. Independent
        # scalar equations span the full system of simultaneous zeros.
        if variables:
            c = Matrix.hstack(*((m*x-x*m).reshape(n*n, 1) for m in variables))
            independent = c.T.rref()[1]
        else:
            independent = ()
        row = collapse([c[i, :] for i in independent]) if independent else (0,)*(n-2)
        if next((v for v in row if v), 0) < 0:
            row = tuple(-v for v in row)
        if row not in result:
            result.append(row)
    assert len(result) <= n*(n-1)//2
    return result


def separate(rows, word):
    return all(sum(x for x, bit in zip(row, word) if bit) != 0 for row in rows)
