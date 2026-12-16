# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Compare the walk and deletion criteria with an independent exact rank test.

Run with uv run check.py. The atlas contains all simple graphs up to order seven.
"""
from itertools import combinations

import networkx as nx
from sympy import Matrix, Poly, Symbol, eye, zeros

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


def main():
    count = 0
    hits = []
    for g in nx.graph_atlas_g():
        if not g or not nx.is_connected(g):
            continue
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        char = polynomial(a)
        predicted = deletion_criterion(a, char)
        walks = walk_criterion(a, char)
        rank = spectral_rank(a, char.sqf_part())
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


if __name__ == "__main__":
    main()
