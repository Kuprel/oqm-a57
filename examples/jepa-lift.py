# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Check the integral shift test of Theorem L. Coefficients start at x^0."""

import runpy
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

import networkx as nx
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
PARITY = runpy.run_path(str(ROOT / "examples" / "jepa-parity.py"))
BITS = tuple(product(range(2), repeat=3))


def square(p):
    q = [0] * (2 * len(p) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            q[i + j] += a * b
    return q


def value(p, t, b=0, d=0):
    """Evaluate p(t + b sqrt(d)) in the basis 1, sqrt(d)."""
    u = v = 0
    for x in reversed(p):
        u, v = t * u + b * d * v + x, b * u + t * v
    return u, v


@cache
def shift_norm(p, d, b):
    """Split p(X + b sqrt(d)) by powers and take the product with its conjugate."""
    f = [0] * len(p)
    g = [0] * len(p)
    r, s = [1], [0]
    for x in p:
        for i, (a, c) in enumerate(zip(r, s)):
            f[i] += a * x
            g[i] += c * x
        r, s = (
            [u + b * d * v for u, v in zip([0] + r, s + [0])],
            [v + b * u for v, u in zip([0] + s, r + [0])],
        )
    q = tuple(x - d * y for x, y in zip(square(f), square(g)))
    # A second calculation by Horner at more points than the degree.
    for t in range(len(q)):
        u, v = value(p, t, b, d)
        assert value(q, t) == (u * u - d * v * v, 0)
    return q


def test(p, a, b, c):
    q = shift_norm(shift_norm(p, 2, b), 3, c)
    # Compose by 2X + a via Horner.
    h = [q[-1]]
    for x in reversed(q[:-1]):
        h = [a * v + 2 * w for v, w in zip(h + [0], [0] + h)]
        h[0] += x
    assert len(h) == 4 * (len(p) - 1) + 1
    for t in range(len(h)):
        assert value(h, t) == value(q, 2 * t + a)
    return h


def passes(p):
    modulus = 1 << (4 * (len(p) - 2))
    return [(a, b, c) for a, b, c in BITS if all(x % modulus == 0 for x in test(p, a, b, c))]


def synthetic():
    # A pair of shifted quartets and one even root.
    for a, b, c in BITS:
        factor = shift_norm(shift_norm((-a, 1), 2, b), 3, c)
        other = shift_norm(shift_norm((-a - 10, 1), 2, b), 3, c)
        q = [0] * 9
        for i, x in enumerate(factor):
            for j, y in enumerate(other):
                q[i + j] += x * y
        assert (a, b, c) in passes((0, *q))
    assert passes((0, -2, 0, 1))  # Three-vertex path, outside the theorem.
    print("All eight synthetic centers and the three-vertex path passed.")


def check(g, stats):
    if len(g) < 5 or len(g) % 2 == 0 or not nx.is_connected(g):
        return
    stats["connected"] += 1
    rows = tuple(sum(1 << j for j in g[i]) for i in range(len(g)))
    status = PARITY["test"](rows)
    if status not in {"zero", "both"}:
        return
    stats["binary"] += 1
    mat = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
    char = PARITY["polynomial"](mat)
    ok = bool(passes(tuple(map(int, reversed(char.all_coeffs())))))
    stats["lift"] += int(ok)
    stats["binary and simple"] += int(char.is_sqf)
    stats["lift and simple"] += int(ok and char.is_sqf)
    if not ok:
        assert PARITY["spectral_rank"](mat, char.sqf_part()) != 2


def example():
    g = nx.from_graph6_bytes(b"FXQgg")
    mat = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
    char = PARITY["polynomial"](mat)
    rows = tuple(sum(1 << j for j in g[i]) for i in range(len(g)))
    assert PARITY["test"](rows) == "both"
    assert char.is_sqf and PARITY["spectral_rank"](mat, char) == 3
    p = tuple(map(int, reversed(char.all_coeffs())))
    assert p == (2, -7, 0, 15, -2, -9, 0, 1)
    exponents = []
    for bits in BITS:
        q = test(p, *bits)
        exponents.append(min((v & -v).bit_length() - 1 for v in q if v))
    assert exponents == [4, 18, 2, 14, 16, 2, 18, 3]
    print("FXQgg has average rank three. Divisibility exponents", exponents)


def main():
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    synthetic()
    example()
    atlas, census = Counter(), Counter()
    for g in nx.graph_atlas_g():
        check(g, atlas)
    lines = (ROOT / "output" / "candidates.g6").read_bytes().splitlines()
    for line in lines:
        check(nx.from_graph6_bytes(line), census)
    keys = ("connected", "binary", "lift", "binary and simple", "lift and simple")
    assert [atlas[k] for k in keys] == [874, 49, 31, 3, 0]
    assert [census[k] for k in keys] == [235, 67, 52, 0, 0]
    print("Atlas at orders five and seven", dict(atlas))
    print("Earlier census survivors at odd orders five through eleven", dict(census))


if __name__ == "__main__":
    main()
