# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Compare Hall's condition, matching and exact ranks for Theorem F."""

import sys
from collections import Counter
from pathlib import Path

import networkx as nx
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check import polynomial, spectral_rank


def shortage(g):
    """Largest value of |S| minus |N(S)| over all vertex sets."""
    rows = [sum(1 << v for v in g[u]) for u in range(len(g))]
    neighborhoods = [0]
    gap = alpha = 0
    for s in range(1, 1 << len(g)):
        bit = s & -s
        neighbors = neighborhoods[s ^ bit] | rows[bit.bit_length() - 1]
        neighborhoods.append(neighbors)
        gap = max(gap, s.bit_count() - neighbors.bit_count())
        if not neighbors & s:
            alpha = max(alpha, s.bit_count())
    return gap, alpha


def double_cover(g):
    n = len(g)
    h = nx.Graph()
    h.add_nodes_from(range(2 * n))
    h.add_edges_from((u, n + v) for u in g for v in g[u])
    matching = nx.bipartite.maximum_matching(h, top_nodes=set(range(n)))
    targets = [matching[u] - n for u in range(n) if u in matching]
    assert len(set(targets)) == len(targets)
    assert all(g.has_edge(u, matching[u] - n) for u in range(n) if u in matching)
    return n - len(targets)


def check(g, stats):
    assert nx.is_connected(g)
    n = len(g)
    gap, alpha = shortage(g)
    assert gap == double_cover(g)
    stats["connected"] += 1
    stats["Hall"] += gap == 0
    a = Matrix([[int(g.has_edge(u, v)) for v in g] for u in g])
    char = polynomial(a)
    if spectral_rank(a, char.sqf_part()) != 2:
        return
    stats["rank two"] += 1
    assert gap <= 1
    if n % 2:
        assert char.is_sqf
    if n >= 6:
        assert any(f.degree() > 1 for f, _ in char.factor_list()[1])
    if n >= 4:
        assert gap == 0 and 2 * alpha <= n
        stats["rank two with cover"] += 1
    if nx.is_bipartite(g):
        stats["rank two bipartite"] += 1
        if n % 2:
            assert nx.is_isomorphic(g, nx.path_graph(3)) and gap == 1
        else:
            assert 2 * len(nx.max_weight_matching(g, maxcardinality=True)) == n


def main():
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    small, earlier = Counter(), Counter()
    for g in nx.graph_atlas_g():
        if g and nx.is_connected(g):
            check(g, small)
    print("Connected atlas through order seven", dict(small))
    for line in (ROOT / "output" / "candidates.g6").read_bytes().splitlines():
        check(nx.from_graph6_bytes(line), earlier)
    print("Previous census candidates through order eleven", dict(earlier))
    assert earlier["connected"] == 566
    assert earlier["rank two"] == 9 and earlier["rank two with cover"] == 8
    print("Spanning permutation, independence, spectrum and matching checks passed.")


if __name__ == "__main__":
    main()
