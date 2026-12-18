# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Exact integer layer construction, and its linear inverse.

Run "uv run layers.py" for the worked example in Construction.pdf, or
"uv run layers.py my-layers.json" with a list of n integer n-by-n layers.
"uv run layers.py --roundtrip" checks the inverse against the census.
"""
import argparse
from itertools import combinations, product
import json
from pathlib import Path

import networkx as nx
from sympy import Matrix, eye, zeros

from pencil import Pencil


def flatten(m):
    return m.reshape(m.rows*m.cols, 1)


def columns(m, u, count):
    v = eye(m.rows)[:, u]
    vectors = [v]
    for _ in range(1, count):
        v = m*v
        vectors.append(v)
    return Matrix.hstack(*vectors)


def recover(a):
    """Solve AX=XA and X[:,u] in the column span of [e_u,...,A^(n-1)e_u].

    Use a basis of the left nullspace for each membership condition.
    Unknowns are the n^2 entries of X in row-major order. The resulting
    basis of the intrinsic space is rational, with no symmetry imposed.
    """
    n = a.rows
    if n != a.cols or a != a.T:
        raise ValueError("Expected a symmetric matrix.")
    equations = []
    for i, j in product(range(n), repeat=2):
        row = [0]*(n*n)
        for k in range(n):
            row[k*n+j] += a[i, k]
            row[i*n+k] -= a[k, j]
        equations.append(row)
    for u in range(n):
        for f in columns(a, u, n).T.nullspace():
            row = [0]*(n*n)
            for v in range(n):
                row[v*n+u] = f[v]
            equations.append(row)
    return [x.reshape(n, n) for x in Matrix(equations).nullspace()]


def integer_basis(a, space):
    """Select bounded layers in a recovered, productive space.

    Use the power matrices, then supported sign projectors on one loop
    class in the repeated case. The inverse itself only needs recover().
    """
    n = a.rows
    if len(space) != n:
        raise ValueError("The recovered space must have dimension n.")
    basis = Matrix.hstack(*(flatten(m) for m in space))
    layers = [eye(n)]
    for _ in range(1, n):
        layers.append(layers[-1]*a)
    if Matrix.hstack(*(flatten(m) for m in layers)).rank() < n:
        side = [u for u in range(n) if all(m[u, u] == m[0, 0] for m in space)]
        for t in range(1-n, n):
            for v in (a-t*eye(n))[:, side].nullspace():
                v = v / v[0]
                if not all(abs(x) == 1 for x in v):
                    raise ValueError("Expected a supported sign direction.")
                w = zeros(n, 1)
                for i, u in enumerate(side):
                    w[u] = v[i]
                layers.append(w*w.T)
    candidates = Matrix.hstack(*(flatten(m) for m in layers))
    chosen = candidates.rref()[1]
    if len(chosen) != n or basis.row_join(candidates).rank() != n:
        raise ValueError("The bounded layers do not span the recovered space.")
    return [layers[i] for i in chosen]


class Table:
    """Compile integer data before any edge bits are chosen."""

    def __init__(self, layers):
        n = self.n = len(layers)
        if n < 2:
            raise ValueError("At least two layers are required.")
        if any(m.shape != (n, n) or m != m.T for m in layers):
            raise ValueError("Expected n symmetric n-by-n layers.")
        if any(v.is_Integer is not True or not -1 <= v <= n**(n-1)
               for m in layers for v in m):
            raise ValueError("Entries must be integers in the stated palette.")
        if any(x*y != y*x for x, y in combinations(layers, 2)):
            raise ValueError("The two-step balance equations failed.")
        self.data = Matrix.hstack(*(flatten(m) for m in layers))
        if self.data.rank() != n:
            raise ValueError("The n layers must be independent.")
        loops = self.data[[u*(n+1) for u in range(n)], :]
        varying = next((i for i in range(n) if len(set(loops[:, i])) > 1), None)
        if varying is None:
            raise ValueError("All loop profiles agree.")
        coordinate = list(loops[:, varying])
        left, right = min(coordinate), max(coordinate)
        a, b = coordinate.index(left), coordinate.index(right)
        if a > b:
            a, b, left, right = b, a, right, left
        self.height = [(v-left)/(right-left) for v in coordinate]
        for u, z in enumerate(self.height):
            if loops[u, :] != (1-z)*loops[a, :] + z*loops[b, :]:
                raise ValueError("The loop labels do not lie on a line.")

        # Select the two loops followed by n-2 free unordered positions.
        centers = {a, b}
        choices = [(a, a), (b, b)] + [
            (i, j) if i in centers else (j, i) for i, j in combinations(range(n), 2)
            if i in centers or j in centers
        ]
        rows = self.data[[i*n+j for i, j in choices], :]
        pivots = rows.T.rref()[1]
        if len(pivots) != n or pivots[:2] != (0, 1):
            raise ArithmeticError("The two-star span failed.")
        self.loops = (a, b)
        self.free = [choices[i] for i in pivots[2:]]
        self.rule = self.data * rows[list(pivots), :].inv()[:, 2:]

        # The pencil and all components are fixed before trying any words.
        self.covered = all(any(self.data[i, :]) for i in range(n*n))
        self.pencil = Pencil(layers, self.rule)
        self.layers = layers

        # Independently check the construction by local powers in roundtrip().
        # Pick r_u independent rows of the incident layer columns.
        # On this subspace the chosen rows are injective coordinates.
        self.rows = [list(Matrix.hstack(*(m[:, u] for m in layers)).T.rref()[1])
                     for u in range(n)]

    def complete(self, bits):
        if len(bits) != self.n-2 or any(x not in (0, 1) for x in bits):
            raise ValueError("Expected n-2 bits.")
        return (self.rule * Matrix(self.n-2, 1, bits)).reshape(self.n, self.n)

    def local(self, m):
        # The first r_u power columns suffice. Once dependent, subsequent
        # powers stay in their span. No adjacency spectrum is computed.
        for u, rows in enumerate(self.rows):
            if columns(m, u, len(rows))[rows, :].det() == 0:
                return False
        return True

    def words(self, connected=True):
        if connected and not self.covered:
            return
        for bits in product((0, 1), repeat=self.n-2):
            if not self.pencil.injective(bits):
                continue
            m = self.complete(bits)
            if any(v not in (0, 1) for v in m):
                continue
            g = nx.Graph()
            g.add_nodes_from(range(self.n))
            g.add_edges_from((i, j) for i, j in combinations(g, 2) if m[i, j])
            yield bits, g


def check_words(t):
    """Compare three exclusions, including at nonbinary completions."""
    from linear import exclusions, separate
    rules = exclusions(t.layers, t.rule)
    accepted = dict(t.words(connected=False))
    for word in product((0, 1), repeat=t.n-2):
        m = t.complete(word)
        local = t.local(m)
        if t.pencil.injective(word) != local:
            raise ArithmeticError(f"Pencil disagreement for {word}")
        if separate(rules, word) != local:
            raise ArithmeticError(f"Linear comparison failed for {word}")
        if (word in accepted) != (local and all(x in (0, 1) for x in m)):
            raise ArithmeticError(f"Acceptance mismatch for {word}")
        if word in accepted and nx.is_connected(accepted[word]) != t.covered:
            raise ArithmeticError(f"Coverage mismatch for {word}")
    return 2**(t.n-2)


def roundtrip():
    from census import winners
    count = checked = 0
    for code in winners():
        g = nx.from_graph6_bytes(code.encode())
        a = Matrix([[int(g.has_edge(u, v)) for v in g] for u in g])
        space = recover(a)
        t = Table(integer_basis(a, space))
        checked += check_words(t)
        word = tuple(int(a[u, v]) for u, v in t.free)
        if t.complete(word) != a or not t.local(a):
            raise ArithmeticError(code)
        accepted = list(t.words())
        if not any(bits == word and nx.utils.graphs_equal(g, h) for bits, h in accepted):
            raise ArithmeticError(f"Labelled recovery failed for {code}")
        print(f"{code}  dimension={len(space)}  bits={''.join(map(str, word))}  "
              f"skew dimension={t.pencil.dimension}  connected words={len(accepted)}")
        count += 1
    if count != 9:
        raise ArithmeticError("Unexpected census size.")
    print("All nine labelled graphs recovered exactly.")
    for n, edges in [(2, []), (3, [(0, 1)]), (4, [(0, 1), (2, 3)])]:
        a = zeros(n)
        for u, v in edges:
            a[u, v] = a[v, u] = 1
        t = Table(integer_basis(a, recover(a)))
        checked += check_words(t)
        if t.covered or list(t.words()) or not any(t.complete(w) == a for w, _ in t.words(False)):
            raise ArithmeticError("Failed disconnected control.")
    print(f"All {checked} words agree by pencil, linear exclusions and local powers across 12 tables.")
    print("Disconnected controls 2K1, K1 + K2 and 2K2 passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group()
    task.add_argument("layers", nargs="?", type=Path)
    task.add_argument("--roundtrip", action="store_true")
    args = parser.parse_args()
    if args.roundtrip:
        return roundtrip()
    path = args.layers or Path(__file__).with_name("four.json")
    t = Table([Matrix(m) for m in json.loads(path.read_text())])
    print("Zero-based loop positions", t.loops)
    print("Free edge positions", t.free)
    print("All pairs covered", t.covered)
    print("Dimension of the skew space", t.pencil.dimension)
    for w in product((0, 1), repeat=t.n-2) if t.n == 4 else ():
        print("".join(map(str, w)), "injective" if t.pencil.injective(w) else "singular")
    for bits, g in t.words():
        code = nx.to_graph6_bytes(g, header=False).decode().strip()
        print(f"{''.join(map(str, bits))}  graph6={code}  edges={sorted(g.edges())}")


if __name__ == "__main__":
    main()
