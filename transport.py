# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Exercise page 9, including each proposed permutation, on the census tables and relabelled variants."""
from collections import defaultdict
from itertools import permutations, product
from math import factorial

import networkx as nx
from sympy import Matrix

from census import winners
from layers import Table, integer_basis, recover


class Sample:
    def __init__(self, code, dictionary, variant=False):
        g = nx.from_graph6_bytes(code.encode())
        n = len(g)
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        if variant:
            order = list(range(1, n)) + [0]
            a = a.extract(order, order)
        basis = integer_basis(a, recover(a))
        table = Table(basis[::-1] if variant else basis)
        self.loops = table.loops
        self.free = table.free
        self.graphs = dict(table.words())
        self.matrices = {w: tuple(map(int, table.complete(w))) for w in self.graphs}
        # Independent equality test for spaces. Simultaneous relabelling
        # acts orthogonally on the n^2 coordinates, so it must transport
        # the orthogonal projection onto their column span as well.
        L = table.data
        projection = L * (L.T * L).inv() * L.T
        # Use a shared dictionary of exact rationals for fast equality.
        self.proj = [tuple(dictionary.setdefault(x, len(dictionary)) for x in row)
                     for row in projection.tolist()]
        self.diag = tuple(row[i] for i, row in enumerate(self.proj))


def via_spaces(n, source, target):
    found = set()
    preserved = 0
    positions = tuple(product(range(n), repeat=2))
    for p in permutations(range(n)):  # target labels to source labels
        # First check the diagonal of the permuted projection.
        if any(target.diag[k] != source.diag[p[i]*n+p[j]]
               for k, (i, j) in enumerate(positions)):
            continue
        perm = tuple(p[i]*n+p[j] for i, j in positions)
        if any(source.proj[a][b] != target.proj[i][j]
               for i, a in enumerate(perm) for j, b in enumerate(perm)):
            continue
        preserved += 1
        for w, m in source.matrices.items():
            word = tuple(m[p[i]*n+p[j]] for i, j in target.free)
            if word not in target.graphs:
                raise ArithmeticError("A transported code failed the target word tests.")
            found.add((w, word, p))
    return found, preserved


def via_graphs(n, source, target):
    found = set()
    for w, g in source.graphs.items():
        for t, h in target.graphs.items():
            for p in nx.isomorphism.GraphMatcher(h, g).isomorphisms_iter():
                found.add((w, t, tuple(p[i] for i in range(n))))
    return found


def main():
    by_order = defaultdict(list)
    for code in winners():
        g = nx.from_graph6_bytes(code.encode())
        by_order[len(g)].append(code)
    codes = comparisons = positive = maps = cross_table = 0
    for n, names in sorted(by_order.items()):
        dictionary = {}
        tables = [Sample(name, dictionary) for name in names]
        variants = [Sample(name, dictionary, variant=True) for name in names]
        for v in variants:
            if not any(t.proj == v.proj and t.loops == v.loops and set(t.free) == set(v.free)
                       for t in tables):
                tables.append(v)
        words = sum(len(t.graphs) for t in tables)
        valid = 0
        for x, y in product(tables, repeat=2):
            predicted, count = via_spaces(n, x, y)
            actual = via_graphs(n, x, y)
            if predicted != actual:
                raise ArithmeticError(f"Transport mismatch at order {n}.")
            maps += count
            valid += len(actual)
            if x is not y:
                cross_table += len(actual)
        print(f"n={n}  tables={len(tables)}  codes={words}  matching triples={valid}")
        comparisons += words**2 * factorial(n)
        positive += valid
        codes += words
    if not cross_table or not comparisons or not positive:
        raise ArithmeticError("The transport check needs positive cross-table cases.")
    print(f"{codes} codes, {comparisons:,} ordered code-pair/permutation triples.")
    print(f"{maps} space transports, {positive} matching triples, {cross_table} between distinct tables.")
    print("Parameter transport agrees exactly with graph isomorphism for every triple.")


if __name__ == "__main__":
    main()
