# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Compare the walk and deletion criteria with an independent exact rank test.

Run with uv run check.py. The atlas contains all simple graphs up to order seven.
"""
from collections import Counter
from itertools import combinations

import networkx as nx
from sympy import Matrix, Poly, Rational, Symbol, eye, ones, zeros

x = Symbol("x")


def polynomial(a):
    return Poly(a.charpoly(x).as_expr(), x)


def deletion_criterion(a, char):
    n = a.rows
    deleted = [polynomial(a.minor_submatrix(i, i)) for i in range(n)]
    if char.is_sqf:
        # The monic polynomials must span an affine line.
        diffs = [p - deleted[0] for p in deleted]
        pivot = next((p for p in diffs if not p.is_zero), None)
        return pivot is not None and all(
            pivot.LC() * p == p.nth(pivot.degree()) * pivot for p in diffs
        )

    # Two vertices are strongly cospectral iff the single deletions agree
    # and the double-deletion quotient has square-free reduced denominator.
    def same(i, j):
        if deleted[i] != deleted[j]:
            return False
        idx = [v for v in range(n) if v not in (i, j)]
        num = polynomial(a.extract(idx, idx))
        return char.exquo(char.gcd(num)).is_sqf

    representatives = []
    for v in range(n):
        if not any(same(u, v) for u in representatives):
            representatives.append(v)
            if len(representatives) > 2:
                return False
    return len(representatives) == 2


def walk_criterion(a, char):
    n = a.rows
    powers = [eye(n)]
    for _ in range(1, n):
        powers.append(powers[-1] * a)
    if char.is_sqf:
        # Subtract the profile of vertex zero to get the affine dimension.
        differences = Matrix([[p[i, i] - p[0, 0] for p in powers] for i in range(n)])
        return differences.to_DM().rank() == 1

    def swap(i, j):
        # Both directions must use the very same coefficients.
        lhs = Matrix.hstack(*(p[:, i].col_join(p[:, j]) for p in powers))
        rhs = powers[0][:, j].col_join(powers[0][:, i])
        return lhs.to_DM().rank() == lhs.row_join(rhs).to_DM().rank()

    other = next((j for j in range(1, n) if not swap(0, j)), None)
    return other is not None and all(swap(0, j) or swap(other, j) for j in range(n))


def spectral_rank(a, minimal):
    # Apply (m(s) - m(t))/(s - t) to left and right multiplication by A,
    # on each diagonal matrix unit. Its eigenvalue on block (i,j) is
    # zero for i != j and nonzero for i == j. See the proof in README.md.
    n = a.rows
    powers = [eye(n)]
    for _ in range(1, minimal.degree()):
        powers.append(powers[-1] * a)
    pairs = list(combinations(range(n), 2)) + [(i, i) for i in range(n)]
    columns = []
    for v in range(n):
        image = zeros(n)
        for k in range(1, minimal.degree() + 1):
            c = minimal.nth(k)
            if c:
                for i in range(k):
                    image += c * powers[i][:, v] * powers[k - 1 - i][v, :]
        columns.append([image[i, j] for i, j in pairs])
    return Matrix(columns).to_DM().rank()


def distance_checks(g, a, rank):
    """Check the two matrix identities over the rationals, for every center."""
    n = len(g)
    dist = dict(nx.all_pairs_shortest_path_length(g))
    diameter = max(max(row.values()) for row in dist.values())
    common = {}
    for u in g:
        for v in g:
            counts = Counter((dist[u][t], dist[v][t]) for t in g)
            if counts != common.setdefault(dist[u][v], counts):
                return None
    sizes = [common[0][r, r] for r in range(diameter + 1)]
    assert sum(sizes) == n
    lap = sum(a[0, :]) * eye(n) - a
    diag = zeros(n)
    for center in g:
        d = dist[center]
        green = zeros(n)
        for r in range(diameter):
            ball = Matrix([int(d[u] <= r) for u in g])
            cut = ball - ones(n, 1) * sum(ball) / n
            edges = sum(d[u] <= r < d[v] or d[v] <= r < d[u] for u, v in g.edges)
            assert edges > 0
            green += cut * cut.T / edges
        projection = Matrix(n, n, lambda i, j:
                            Rational(int(d[i] == d[j]), sizes[d[i]]))
        assert lap * green == projection - ones(n) / n
        assert a * green == green * a
        diag[center, :] = green.diagonal()
    last = Matrix(n, n, lambda i, j: int(dist[i][j] == diameter))
    assert lap * diag == eye(n) + last / sizes[-1] - 2 * ones(n) / n
    primitive = True
    for r in range(1, diameter + 1):
        h = nx.Graph()
        h.add_nodes_from(g)
        h.add_edges_from((i, j) for i, j in combinations(g, 2) if dist[i][j] == r)
        primitive = primitive and nx.is_connected(h)
    if primitive:
        assert rank == (1 if n == 2 else n)
    # The last identity below also tests the stronger kernel formula of Nistal.
    assert rank == (last + sizes[-1] * eye(n)).to_DM().rank()
    return (n, diameter, primitive, rank)


def additional_graphs():
    yield "Petersen", nx.petersen_graph()
    yield "Icosahedron", nx.icosahedral_graph()
    yield "Dodecahedron", nx.dodecahedral_graph()
    yield "Heawood", nx.heawood_graph()
    yield "Desargues", nx.desargues_graph()
    yield "Cube", nx.cubical_graph()
    clebsch = nx.Graph()
    clebsch.add_edges_from((i, i ^ bit) for i in range(16) for bit in (1, 2, 4, 8, 15))
    yield "Clebsch", clebsch
    yield "C9", nx.cycle_graph(9)
    yield "C11", nx.cycle_graph(11)
    yield "C12", nx.cycle_graph(12)
    yield "Hamming(2,3)", nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3))
    triples = list(combinations(range(7), 3))
    odd = nx.Graph()
    odd.add_edges_from((u, v) for u, v in combinations(triples, 2) if set(u).isdisjoint(v))
    yield "Odd graph O4", odd


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that every assertion is checked.")
    count = 0
    hits = []
    regular = []
    for g in nx.graph_atlas_g():
        if not g or not nx.is_connected(g):
            continue
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        char = polynomial(a)
        predicted = deletion_criterion(a, char)
        walks = walk_criterion(a, char)
        rank = spectral_rank(a, char.sqf_part())
        result = distance_checks(g, a, rank)
        if result is not None:
            regular.append((g.name, *result))
        if predicted != (rank == 2) or walks != predicted:
            raise AssertionError((g.name, predicted, walks, rank))
        if nx.is_tree(g) and predicted != (len(g) in (3, 4) and max(dict(g.degree()).values()) == 2):
            raise AssertionError(("tree classification", g.name, rank))
        if predicted:
            hits.append((g.name, len(g), "simple" if char.is_sqf else "repeated"))
        count += 1
    if count != 996 or len(hits) != 6:
        raise AssertionError((count, hits))
    print("Walk counts, vertex deletions and spectral rank, exact arithmetic")
    print(f"{count} connected graphs checked, {len(hits)} rank-two graphs, 0 disagreements")
    for hit in hits:
        print(*hit)
    print()
    print(f"Distance-regular graphs in the atlas: {len(regular)}")
    print("Graph | vertices | diameter | primitive | mixing rank")
    for name, graph in additional_graphs():
        g = nx.convert_node_labels_to_integers(graph)
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        rank = spectral_rank(a, polynomial(a).sqf_part())
        result = distance_checks(g, a, rank)
        if result is None:
            raise AssertionError(name)
        regular.append((name, *result))
    for row in regular:
        print(" | ".join(map(str, row)))
    print(f"Checked both identities at every center of {len(regular)} distance-regular graphs.")
    print(f"{sum(row[3] for row in regular)} are primitive by connected distance relations.")
    print("All ranks agree, including the order-two exception.")


if __name__ == "__main__":
    main()
