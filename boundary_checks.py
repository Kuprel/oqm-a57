# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["sympy==1.14.0", "networkx==3.7", "gmpy2==2.2.1"]
# ///
"""Independent checks of the moment construction. Run uv run boundary_checks.py."""

import json
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, permutations
from math import factorial
from pathlib import Path

import networkx as nx
from sympy import QQ, Matrix, Poly, Symbol, eye, ones

import check
from boundary import System, field_root, outputs, polynomial, pool, realize, reconstruct
from boundary_local import codes, selected, supports
from boundary_orders import counts, from_order
from boundary_tables import from_matrix, recover, unmarked
from census import winners

ROOT = Path(__file__).resolve().parent


def matrix(g):
    return Matrix(len(g), len(g), lambda i, j: int(g.has_edge(i, j)))


def word(a, pair):
    p = eye(a.rows)[:, list(pair)].row_join(ones(a.rows, 1))
    return System(eye(a.rows), a, p).record()


def graph(a, pair):
    n = a.rows
    assert a == a.T and all(x in (0, 1) for x in a) and not any(a.diagonal())
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((u, v) for u in g for v in range(u) if a[u, v])
    g.nodes[pair[0]]["mark"] = 1
    g.nodes[pair[1]]["mark"] = 2
    return g


def isomorphic(g, h):
    return nx.is_isomorphic(g, h, node_match=lambda a, b: a == b)


def endpoint_pairs(a):
    """Independent for these two-state examples, including the double root."""
    p = check.polynomial(a)
    n = a.rows
    deleted = [check.polynomial(a.minor_submatrix(i, i)) for i in range(n)]

    def same(i, j):
        if i == j:
            return True
        if deleted[i] != deleted[j]:
            return False
        keep = [v for v in range(n) if v not in (i, j)]
        sub = check.polynomial(a.extract(keep, keep))
        return p.exquo(p.gcd(sub)).is_sqf

    part = [same(i, 0) for i in range(n)]
    assert len(set(part)) == 2
    for i, j in permutations(range(n), 2):
        assert same(i, j) == (part[i] == part[j])
        if part[i] != part[j]:
            yield (i, j)


def validate(w, hit):
    a, marks, levels = hit
    g = graph(a, marks)
    assert nx.is_connected(g)
    assert word(a, marks) == w
    p = check.polynomial(a)
    assert check.spectral_rank(a, p.sqf_part()) == 2
    assert check.walk_criterion(a, p) and check.deletion_criterion(a, p)
    assert set(levels) == {0, 1} and levels[marks[0]] == 0 and levels[marks[1]] == 1
    assert marks in set(endpoint_pairs(a))
    return g


def fresh(w):
    """Choose the local codes without giving that search access to the pool."""
    s = reconstruct(w)
    assert s.record() == w
    local = codes(s)
    b = pool(s)
    coeffs, terms = polynomial(b, s)
    keys = list(terms)
    alt = list(selected(s, local, b))
    assert max(coeffs) <= s.n and len(keys) == coeffs.get(s.n, 0)
    assert sorted(keys) == sorted(alt)
    assert len(set(keys)) == len(keys)
    return s, local, b, coeffs, [realize(s, b, k) for k in keys]


def census_check(limit):
    # Obtain new results before reading the graph6 fixtures.
    generated = {n: from_order(n) for n in range(1, limit + 1)}
    expected = defaultdict(lambda: defaultdict(list))
    totals = defaultdict(int)
    for g6 in winners():
        g = nx.from_graph6_bytes(g6.encode())
        n, a = len(g), matrix(g)
        group = list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        totals[n] += factorial(n) // len(group)
        remaining = set(endpoint_pairs(a))
        while remaining:
            i, j = min(remaining)
            orbit = {(m[i], m[j]) for m in group}
            assert orbit <= remaining and len(orbit) == len(group)
            remaining -= orbit
            expected[n][word(a, (i, j))].append(graph(a, (i, j)))

    print(" n  prefixes   shifts    words profiles   useful  marked  labelled")
    for n in range(1, limit + 1):
        stats, hits = generated[n]
        assert set(hits) == set(expected[n])
        assert counts(n, hits)[2] == totals[n]
        print(
            f"{n:2}",
            *(f"{stats[k]:8}" for k in ("prefixes", "shifts", "words", "profiles")),
            *(f"{i:7}" for i in counts(n, hits)),
        )
    # Independently reconstruct every marked class of every census example.
    nwords = nclasses = local_nontrivial = 0
    for n in sorted(expected):
        for w, refs in expected[n].items():
            s, _, _, _, realized = fresh(w)
            nwords += 1
            nclasses += len(realized)
            local_nontrivial += s.index > 1
            if n <= limit:
                assert realized == generated[n][1][w]
            targets = [validate(w, hit) for hit in realized]
            assert len(targets) == len(refs)
            assert all(sum(isomorphic(g, h) for h in targets) == 1 for g in refs)
    print(
        f"All nine census graphs. {nwords} records, {nclasses} marked classes, "
        f"{local_nontrivial} nontrivial walk-lattice indices."
    )
    assert len(list(winners())) == 9


def small_words():
    w = word(matrix(nx.cycle_graph(4)), (0, 1))
    s, local, b, coeffs, hits = fresh(w)
    assert s.index == 1 and not local and len(b) == 1
    assert coeffs == {0: 1, 4: 1} and len(hits) == 1
    assert nx.is_isomorphic(validate(w, hits[0]), nx.cycle_graph(4))
    print("Order 4. Trivial discriminant. Polynomial 1 + z^4. One marked cycle.")
    w = tuple(map(tuple, json.loads((ROOT / "examples" / "word7.json").read_text())))
    s, local, b, coeffs, hits = fresh(w)
    assert s.index == 1 and not local and len(b) == 1
    assert s.shift.charpoly().all_coeffs() == [1, 0, -8, -4, 11, 4, -4, 0]
    assert coeffs == {0: 1, 3: 1} and len(hits) == 0
    a, c, j = [s.ports[:, k] for k in range(3)]
    expected = {(0, tuple(a)), (0, tuple(j - a - c - s.shift * c)), (1, tuple(c))}
    assert {(t, tuple(x)) for t, x in b[(0,) * 7]} == expected
    print("Order 7. Trivial discriminant. Polynomial 1 + z^3. No output.")


def example16():
    w = tuple(map(tuple, json.loads((ROOT / "examples" / "word16.json").read_text())))
    s, local, b, coeffs, hits = fresh(w)
    assert s.index == 12288
    assert {p: len(group) for p, group in local.items()} == {2: 5, 3: 1}
    assert len(b) == 23 and sum(map(len, b.values())) == 24 and len(hits) == 2
    graphs = [validate(w, hit) for hit in hits]
    assert not nx.is_isomorphic(*graphs)
    cliques = [
        sum(all(g.has_edge(u, v) for u, v in combinations(c, 2)) for c in combinations(g, 4))
        for g in graphs
    ]
    assert sorted(cliques) == [0, 4]
    masses = sorted(weight for weight, _ in supports(s, local, b))
    assert masses == [8, 8, 8, 16, 16]
    assert [coeffs[i] for i in range(17)] == [
        1,
        22,
        168,
        730,
        2154,
        4706,
        7992,
        10862,
        12011,
        10868,
        8008,
        4732,
        2184,
        756,
        184,
        28,
        2,
    ]
    refs = ["O``H?f_sD`MABkB[@XoMY", "O``H?f_sL_M@BeBX`[_Mp"]
    for ref in refs:
        original = nx.from_graph6_bytes(ref.encode())
        assert sum(nx.is_isomorphic(original, g) for g in graphs) == 1
    print("Order 16. Index 12288. Local choices 5 at 2 and 1 at 3.")
    print("Polynomial coefficients in increasing degree", [coeffs[i] for i in range(17)])
    print("Five shell sizes", masses, "and counts of 4-cliques", cliques)
    print("24 eligible vectors, 23 residues, two nonisomorphic graphs.")
    for hit in hits:
        print(
            "Generated",
            nx.to_graph6_bytes(graph(*hit[:2]), header=False).decode().strip(),
            "ordered marks",
            hit[1],
        )


def integer_tables():
    """The canonical construction gets moment words, never graph objects."""
    fixtures = [nx.from_graph6_bytes(x.encode()) for x in winners()]
    targets = {}
    records = set()
    for g in fixtures:
        a = matrix(g)
        records.update(word(a, p) for p in endpoint_pairs(a))
        t, copies = from_matrix(a)
        assert t not in targets
        assert copies == sum(1 for _ in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        assert nx.is_isomorphic(g, graph(recover(t), (0, 1)))
        targets[t] = copies
    found = {}
    for w in records:
        selected = unmarked(w)
        assert selected
        assert all(targets.get(t) == m for t, m in selected.items())
        found.update(selected)
    assert found == targets and len(found) == 9
    print("All 37 marked classes give nine integer tables with the correct automorphism counts.")

    w = tuple(map(tuple, json.loads((ROOT / "examples" / "word16.json").read_text())))
    large = unmarked(w)
    assert len(large) == 2
    cliques = []
    for t, copies in large.items():
        a = recover(t)
        assert from_matrix(a) == (t, copies)
        g = graph(a, (0, 1))
        assert copies == sum(1 for _ in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        cliques.append(sum(len(c) == 4 for c in nx.enumerate_all_cliques(g)))
    assert sorted(cliques) == [0, 4]
    print("Order 16. Both canonical tables recovered. Automorphism counts", sorted(large.values()))
    # A zero table cannot span. Reject an altered final step inconsistent with the other columns.
    t, _ = from_matrix(matrix(nx.cycle_graph(4)))
    broken = [list(row) for row in t]
    broken[0][-1] += 1
    for invalid in [[[0] * 10] * 4, broken, [[0] * 9] * 4]:
        try:
            recover(invalid)
        except ValueError:
            continue
        raise AssertionError("Accepted an invalid table.")


def negatives():
    """Exercise the number-field square-root and rejection branches."""
    x = Symbol("x")
    for f in [x * x - 2, x**3 - 3 * x + 1, x**4 - 10 * x * x + 1]:
        poly = Poly(f, x, domain=QQ)
        for sq in [0, 1, (1 + 2 * x - x * x) ** 2]:
            target = Poly(sq, x, domain=QQ).rem(poly)
            answer = field_root(poly, [target.nth(i) for i in range(poly.degree())])
            assert answer is not None
            root = Poly.from_list(list(reversed(answer)), x, domain=QQ)
            assert (root**2 - target).rem(poly).is_zero
        assert field_root(poly, [-QQ.to_sympy(QQ.one)] + [0] * (poly.degree() - 1)) is None
    for g in [
        nx.path_graph(5),
        nx.complete_graph(6),
        nx.cycle_graph(6),
        nx.disjoint_union(nx.path_graph(3), nx.path_graph(3)),
    ]:
        a = matrix(g)
        assert not any(outputs(word(a, (0, 1))))
    # Two vertices with identical states cannot mark the segment.
    assert not any(outputs(word(matrix(nx.path_graph(3)), (0, 2))))
    w = list(word(matrix(nx.path_graph(3)), (0, 1)))
    for k in range(len(w)):
        changed = w.copy()
        changed[k] = tuple(x + (i == 2) for i, x in enumerate(w[k]))
        assert not any(outputs(changed))
    print("Negative fixtures, altered records and field square roots passed.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled.")
    parser = ArgumentParser()
    parser.add_argument(
        "--through",
        type=int,
        choices=range(1, 9),
        default=8,
        help="maximum order for the independent enumeration (default 8)",
    )
    args = parser.parse_args()
    negatives()
    small_words()
    census_check(args.through)
    example16()
    integer_tables()
    print("Boundary checks passed.")


if __name__ == "__main__":
    main()
