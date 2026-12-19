# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Generate small frame families from integer separators without graph input."""

from itertools import combinations, combinations_with_replacement, product

import networkx as nx
from sympy import Matrix

from families import family, outputs
from products import generate, parameters
from crosscheck import commutant_rank


def reduce_rows(rows):
    """Exact integer elimination. The rows here have at most four columns."""
    basis = []
    for row in rows:
        for p, b in basis:
            if row[p]:
                row = tuple(b[p]*x-row[p]*y for x, y in zip(row, b))
        if any(row):
            p = next(i for i, v in enumerate(row) if v)
            if row[p] < 0:
                row = tuple(-x for x in row)
            basis.append((p, row))
    return len(basis)


def eligible(n, pairs, weights):
    a = [[0]*n for _ in range(n)]
    for (i, j), w in zip(pairs, weights):
        a[i][j] = a[j][i] = w
    powers = [[[int(i == j) for j in range(n)] for i in range(n)], a]
    for _ in range(2, n):
        powers.append([[sum(x*y for x, y in zip(row, col)) for col in a]
                       for row in powers[-1]])
    rows = [tuple(p[i][j] for p in powers) for i, j in pairs]
    if not all(any(row) for row in rows):
        return None
    loops = {tuple(p[i][i] for p in powers) for i in range(n)}
    if reduce_rows(loops) != 2 or reduce_rows(rows) != n:
        return None
    return Matrix(a), len(loops), tuple(Matrix(rows).T.rref()[0])


def sweep(n, alphabet, *, expect_cycles=True):
    pairs = list(combinations_with_replacement(range(n), 2))
    spaces, seen, real = set(), set(), set()
    eligible_count = productive = multi = 0
    obstructed = injective = 0
    example = None
    for weights in product(alphabet, repeat=len(pairs)):
        item = eligible(n, pairs, weights)
        if item is None:
            continue
        z, levels, key = item
        eligible_count += 1
        if key in spaces:
            continue
        spaces.add(key)
        result = family(z)
        r, k = parameters(result[2])
        obstructed += r == 0
        injective += k == 0
        exact = list(generate(z, force_split=True))
        graphs = list(outputs(result))
        assert len(exact) == len(graphs) == result[0] <= min(2**r, (r+1)*2**k)-1
        assert {tuple(a) for a in exact} == {tuple(a) for a in graphs}
        if levels > 2:
            multi += 1
            if example is None:
                example = z
        if result[0]:
            productive += 1
        for a in graphs:
            assert tuple(a) not in seen
            seen.add(tuple(a))
    # Only the independent reference check starts from graphs.
    edges = list(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(edges)):
        g = nx.empty_graph(n)
        g.add_edges_from(e for e, bit in zip(edges, bits) if bit)
        if nx.is_connected(g) and commutant_rank(g) == 2:
            real.add(tuple(int(j in g[i]) for i in g for j in g))
    assert len(real) == {3: 3, 4: 21}[n]
    if not expect_cycles:
        missing = {a for a in real if all(sum(a[i*n:(i+1)*n]) == 2 for i in range(n))}
        assert n == 4 and len(missing) == 3 and real-missing == seen
    else:
        assert real == seen
    print(f"n={n}, alphabet {tuple(alphabet)}, {len(alphabet)**len(pairs):,} separators, {eligible_count} eligible, "
          f"{len(spaces)} spaces, {multi} with >2 levels, {productive} productive, "
          f"{len(seen)} labelled graphs. Missing {len(real-seen)}.", flush=True)
    print(f"Product test: {obstructed} with r=0, {injective} with k=0. All families matched.")
    if example is not None:
        print("Example with >2 levels", example.tolist())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    sweep(3, range(-2, 3))
    sweep(4, range(-1, 2), expect_cycles=False)
    sweep(4, range(3))
