# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["sympy==1.14.0", "networkx==3.7", "gmpy2==2.2.1"]
# ///
"""Exact checks for Theorem U. Run uv run examples/sizes.py.

The full digit formula grows too fast to use as a graph census. We check it
at order one and with sharper constants at order two, check the arithmetic
on other small polynomials, and compare the three ranks on the graph atlas
with a separate minimal-polynomial method.
"""

import sys
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from random import Random

import networkx as nx
from gmpy2 import divexact, mpz
from sympy import Matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import polynomial, spectral_rank


def matrices(x):
    """Rows of the three integer matrices. The root is vertex 0."""
    n = len(x)
    c, w, h = [], [], []
    for i, j in product(range(n), repeat=2):
        row = [0] * (n * n)
        for u in range(n):
            row[u * n + j] += x[i][u]
            row[i * n + u] -= x[j][u]
        c.append(row)
        w.append(row + [int(i == j == v) for v in range(n)])
        if i == j:
            h.append([1] + [0] * (n - 1))
        else:
            h.append([x[i][j] * ((i == v) - (j == v)) for v in range(n)])
    return c, w, h


def gram(m):
    return [[mpz(sum(x * y for x, y in zip(a, b, strict=True))) for b in m] for a in m]


def value(p, z):
    """Bareiss elimination on the positive definite I + zP."""
    a = [[z * x + (i == j) for j, x in enumerate(row)] for i, row in enumerate(p)]
    prev = 1
    for k, row in enumerate(a):
        pivot = row[k]
        assert pivot > 0
        for i in range(k + 1, len(a)):
            other = a[i]
            for j in range(i, len(a)):
                other[j] = divexact(pivot * other[j] - row[i] * row[j], prev)
        prev = pivot
    return prev


def coefficients(m):
    p = gram(m)
    b = value(p, 1) + 1
    v = value(p, b)
    a = []
    for _ in range(len(p) + 1):
        v, digit = divmod(v, b)
        a.append(digit)
    assert v == 0 and a[0] == 1 and sum(a) == b - 1
    return a


def packing(slots, k, h):
    """Return the one integer input and an evaluation-to-zero-count map."""
    m = len(slots)
    length = (h + 1) * (m + 1)
    d = k * length
    base = 2 * mpz(2 * h + 1) ** length * (d + 2) ** m + 2
    places = [(d + 1) ** p for p in slots]
    samples = [base**w for w in places]
    unit = base ** (sum(places) * d)
    mask = prod((z ** (d + 1) - 1) // (z - 1) + z**d for z in samples)
    denom = mpz(h + 1) ** length

    def zeros(f):
        y = (h + 1 - f) ** length * mask
        digit = ((2 * y + unit) // (2 * unit)) % base
        return int(digit // denom)

    return samples, zeros


def count_matrix(n, slots, k, h):
    """The formula uses no graph loop. Supply only feasible sizes."""
    samples, zeros = packing(slots, k, h)
    x = [[0] * n for _ in range(n)]
    for (i, j), z in zip(combinations(range(n), 2), samples, strict=True):
        x[i][j] = x[j][i] = z
    coeff = [coefficients(m) for m in matrices(x)]

    @cache
    def below(a, b, c):
        return zeros(sum(v[t] for v, t in zip(coeff, (a, b, c)) if t < len(v)))

    def cell(a, b):
        return sum(
            (-1) ** (3 - i - j - k) * below(a + i, b + j, n + k)
            for i, j, k in product(range(2), repeat=3)
        )

    return [sum(cell(a, a + r) for a in range(n * n + 1)) for r in range(n + 1)]


def coefficient_examples():
    n = 1
    size = n * n + n + 1
    h = 3 * 2**size * factorial(size) * (4 * size) ** size
    assert count_matrix(n, [], 2 * size, h) == [0, 1]
    print("Full formula at order one, counts [0, 1]")

    # At order two use the only available pair in slot zero. The rows
    # below give every coefficient in z of det(I+zMM^t) as a polynomial
    # in the one edge variable x. Direct evaluation at 9 distinct values
    # suffices since each determinant has degree at most 8 in x.
    for x in range(9):
        t = x * x
        expected = [
            [1, 8 * t, 16 * t**2, 0, 0],
            [1, 2 + 8 * t, 1 + 12 * t + 16 * t**2, 4 * t + 16 * t**2, 0],
            [1, 2 + 4 * t, 4 * t, 0, 0],
        ]
        assert [coefficients(m) for m in matrices([[0, x], [x, 0]])] == expected
    assert count_matrix(2, [0], 4, 16 + 29 + 6) == [0, 1, 0]
    print("Order two with exact coefficient bounds and one slot, counts [0, 1, 0]")


def arithmetic_examples():
    rng = Random(57)
    seen = set()
    for slots in ([0], [1], [0, 1], [1, 0]):
        # Nonnegative on binary inputs. Signed coefficients can produce
        # a negative value at the large sample.
        samples, zeros = packing(slots, 2, 4)
        for _ in range(30):
            terms = [
                (rng.randrange(len(slots)), rng.randrange(2), rng.randrange(1, 3))
                for _ in range(2)
            ]

            def f(x, terms=terms):
                return sum((x[i] ** d if b else 1 - x[i] ** d) for i, b, d in terms)

            direct = sum(f(x) == 0 for x in product(range(2), repeat=len(slots)))
            assert zeros(f(samples)) == direct
            seen.add(direct)
        assert zeros(mpz(0)) == (1 << len(slots))
    assert {0, 1, 2} <= seen
    print("124 integer evaluations with signed coefficients, including zero polynomials")


def atlas():
    tab = Counter()
    sizes = Counter()
    counts = Counter()
    ties = Counter()
    for g in nx.graph_atlas_g():
        if not g:
            continue
        n = len(g)
        x = [[int(g.has_edge(i, j)) for j in range(n)] for i in range(n)]
        c, w, h = matrices(x)
        ranks = [Matrix(m).to_DM().rank() for m in (c, w, h)]
        # All atlas graphs through order five and selected larger cases
        # use six integer determinants as well as rational elimination.
        use_det = n <= 5 or sizes[n] < 12 or sizes[n] % 100 == 0
        sizes[n] += 1
        if use_det:
            for m, t in zip((c, w, h), ranks, strict=True):
                v = coefficients(m)
                assert [a > 0 for a in v] == [k <= t for k in range(n * n + 1)]
            counts["det"] += 1
        a = Matrix(x)
        char = polynomial(a)
        r = spectral_rank(a, char.sqf_part())
        assert r == ranks[1] - ranks[0]
        assert (ranks[2] == n) == nx.is_connected(g)
        assert (ranks[0] == n * (n - 1)) == char.is_sqf
        if ranks[2] < n:
            continue
        aut = sum(1 for _ in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        ways, rem = divmod(factorial(n), aut)
        assert not rem
        tab[n, r] += ways
        counts[n] += ways
        if r == 2 and not char.is_sqf:
            ties[n] += ways
    assert sum(sizes.values()) == 1252
    assert [counts[n] for n in range(1, 8)] == [1, 1, 4, 38, 728, 26704, 1866256]
    assert [tab[n, 2] for n in range(1, 8)] == [0, 0, 3, 21, 0, 360, 0]
    assert ties == {4: 3}
    print("1,252 graph atlas entries, rank and connectivity checked")
    print(f"Six integer determinants on {counts['det']} of these inputs")
    for n in range(1, 8):
        print(f"Order {n}, labelled counts by rank from 1 to {n}", [tab[n, r] for r in range(1, n + 1)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    coefficient_examples()
    arithmetic_examples()
    atlas()
