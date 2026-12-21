# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["sympy==1.14.0", "networkx==3.7"]
# ///
"""Check the necessary conditions of Theorem P with exact graph data.

The rule takes the parity of each degree, one matrix-vector product and
the characteristic polynomial in characteristic two. For small examples
we get the polynomial by pairing determinant terms with their inverses.
The surviving permutations are disjoint edges and fixed points.
"""

import sys
from collections import Counter
from functools import cache
from pathlib import Path

import networkx as nx
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check import polynomial, spectral_rank


def binary_product(a, b):
    c = 0
    while a:
        c ^= b if a & 1 else 0
        a >>= 1
        b <<= 1
    return c


def binary_power(a, n):
    c = 1
    while n:
        if n & 1:
            c = binary_product(c, a)
        a = binary_product(a, a)
        n >>= 1
    return c


def matching(rows):
    @cache
    def recur(s):
        if s == 0:
            return 1
        bit = s & -s
        rest = s ^ bit
        p = recur(rest) << 1
        for_edge = rows[bit.bit_length() - 1] & rest
        while for_edge:
            other = for_edge & -for_edge
            p ^= recur(rest ^ other)
            for_edge ^= other
        return p

    return recur((1 << len(rows)) - 1)


@cache
def patterns(n):
    assert n > 0
    # Keys encode F2[x] with bit k for x^k.
    cases = {1 << n: ("zero", 0, 0)}
    if n % 2 == 0:
        cases[binary_power(3, n)] = ("one", 0, 1)
    for b in range(2, n, 2):
        a = n - b
        if a == 1 or a % 2 == 0:
            cases[binary_power(3, b) << a] = ("both", 1, 0)
    if n % 4 == 0:
        cases[binary_power(7, n // 2)] = ("quadratic", 1, 1)
    return cases


def walk(rows, v):
    return sum(((row & v).bit_count() & 1) << i for i, row in enumerate(rows))


def test(rows):
    n = len(rows)
    rule = patterns(n).get(matching(rows))
    if rule is None:
        return "polynomial"
    name, s, p = rule
    u = (1 << n) - 1
    d = walk(rows, u)
    return name if walk(rows, d) == (s * d ^ p * u) else "walk"


def check(g, stats, exact):
    rows = tuple(sum(1 << j for j in g[i]) for i in range(len(g)))
    a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
    char = polynomial(a)
    binary = char.set_modulus(2)
    assert matching(rows) == sum((int(c) & 1) << i for i, c in enumerate(reversed(char.all_coeffs())))
    distinct = sum(f.degree() for f, _ in binary.sqf_list()[1])
    status = test(rows)
    passed = status not in {"walk", "polynomial"}
    assert distinct <= 2 or not passed
    stats["graphs"] += 1
    stats["root bound"] += int(distinct <= 2)
    stats["polynomial"] += int(status != "polynomial")
    stats["walk"] += int(passed)
    if exact:
        rank = spectral_rank(a, char.sqf_part())
        assert distinct <= rank
        assert passed or rank > 2
        stats["rank at most two"] += int(rank <= 2)
        if rank == 2:
            stats["rank two"] += 1
            stats[status + " hits"] += 1


def main():
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    atlas, survivors = Counter(), Counter()
    for g in nx.graph_atlas_g():
        if g:
            check(g, atlas, True)
    assert atlas["graphs"] == 1252
    print("All nonempty atlas entries through order seven", dict(atlas))
    lines = (ROOT / "output" / "candidates.g6").read_bytes().splitlines()
    for line in lines:
        check(nx.from_graph6_bytes(line), survivors, True)
    assert survivors["graphs"] == 566 and survivors["rank two"] == 9
    print("Earlier census survivors through order eleven", dict(survivors))
    print("All distinct-root, characteristic polynomial and walk checks passed.")


if __name__ == "__main__":
    main()
