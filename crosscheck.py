# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Corroborate ranks by the symmetric commutant and illustrate a single family.

The rank calculation uses neither eigenvalues nor a rank-two criterion.
See README.md for the projection argument. Run with uv run crosscheck.py.
"""
from itertools import combinations

import networkx as nx
from sympy import Matrix, Rational, ones, zeros

from census import DATA, winners
from check import deletion_criterion, polynomial, spectral_rank, walk_criterion
from layers import Table


def commutation(g):
    """Linear equations for AB=BA, one column per entry of symmetric B."""
    n = len(g)
    assert set(g) == set(range(n)) and not g.is_directed()
    pairs = list(combinations(range(n), 2))
    indices = [(i, i) for i in range(n)] + pairs
    index = {(i, j): k for k, (i, j) in enumerate(indices)}
    index.update({(j, i): k for k, (i, j) in enumerate(indices)})
    # AB-BA is skew, so the strict upper triangle is sufficient.
    c = zeros(len(pairs), len(indices))
    for r, (i, j) in enumerate(pairs):
        for k in g[i]:
            c[r, index[k, j]] += 1
        for k in g[j]:
            c[r, index[i, k]] -= 1
    return c


def commutant_rank(g):
    """Dimension of the diagonal image by subtraction of nullities."""
    c = commutation(g)
    return len(g) + c[:, len(g):].to_DM().rank() - c.to_DM().rank()


def average(g):
    """Compress the orthogonal projection to the diagonal matrix units."""
    n = len(g)
    c = commutation(g)
    k = c.to_DM().nullspace().to_Matrix()  # basis vectors are rows
    assert c * k.T == zeros(c.rows, k.rows)
    d = k[:, :n]
    # Off-diagonal entries contribute twice to the Frobenius inner product.
    gram = 2 * k * k.T - d * d.T
    return d.T * gram.inv(method="DM") * d


def compare(g, criteria=False):
    rank = commutant_rank(g)
    a = Matrix(len(g), len(g), lambda i, j: int(g.has_edge(int(i), int(j))))
    char = polynomial(a)
    assert rank == spectral_rank(a, char.sqf_part()), (g.name, rank)
    if criteria:
        assert (rank == 2) == walk_criterion(a, char) == deletion_criterion(a, char)
    return rank


def small_graphs():
    atlas = [g for g in nx.graph_atlas_g() if len(g)]
    connected = disconnected = 0
    for g in atlas:
        if compare(g, criteria=True) == 2:
            if nx.is_connected(g):
                connected += 1
            else:
                disconnected += 1
    assert (len(atlas), connected, disconnected) == (1252, 6, 3)
    print("Commutant rank, polynomial rank and both criteria agree on 1,252 nonempty atlas graphs.")
    print("Rank two: 6 connected classes, 3 disconnected classes.")

    codes = (DATA / "candidates.g6").read_bytes().splitlines()
    found = [s.decode() for s in codes if compare(nx.from_graph6_bytes(s)) == 2]
    assert len(codes) == 566 and len(found) == 9 and found == list(winners())
    print("Both ranks agree on all 566 census candidates, including the same nine hits.")


def example_layers():
    """One bounded integer table on two copies of the eight binary triples."""
    slopes = ((1, 3), (3, 1), (-1, 1), (1, -1), (-1, 3), (1, 1), (-3, 1), (-1, -1))
    matrices = []
    for i, (d, b) in enumerate(slopes):
        signs = Matrix([(-1)**((i & u).bit_count()) for u in range(8)])
        q = signs * signs.T
        matrices.extend([Matrix.diag(q, q), (d*q).row_join(b*q).col_join((b*q).row_join(zeros(8)))])
    base = 3*matrices[0] + matrices[1]
    return [matrices[0], base] + [base + m for m in matrices[2:]]


def family():
    table = Table(example_layers())
    assert table.covered and table.free == [(0, j) for j in range(1, 15)]
    sigma = Matrix([1]*8 + [-1]*8)
    expected = (ones(16) + Rational(673, 2405)*sigma*sigma.T) / 16
    assert expected.rank() == 2
    graphs, matrices = [], []
    print("One integer table on 16 vertices, four selected words:")
    for word in ("01011001110000", "01011011110000", "01110101110000", "01110111110000"):
        bits = tuple(map(int, word))
        a = table.complete(bits)
        assert all(v in (0, 1) for v in a) and a == a.T and not any(a.diagonal())
        assert table.pencil.injective(bits)
        assert all(a*m == m*a for m in matrices)
        g = nx.empty_graph(16)
        g.add_edges_from((i, j) for i, j in combinations(range(16), 2) if a[i, j] == 1)
        assert nx.is_connected(g) and all(not nx.is_isomorphic(g, h) for h in graphs)
        assert average(g) == expected
        graphs.append(g)
        matrices.append(a)
        print(f"  {word}  edges={g.size()}  triangles={sum(nx.triangles(g).values()) // 3}")
    print("Four pairwise nonisomorphic graphs, commuting adjacencies, identical rank-two averages.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep all checks enabled.")
    small_graphs()
    family()
