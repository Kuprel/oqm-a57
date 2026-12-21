# /// script
# requires-python = ">=3.11"
# dependencies = ["sympy==1.14.0"]
# ///
"""Canonical integer tables for unmarked outputs. See Boundary.tex, page 7.

Run uv run boundary_tables.py examples/word16.json. Each output is a list of
sorted rows and its multiplicity among ordered pairs. No graph library is used.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path

from sympy import Matrix, eye

from boundary import Rejected, System, integral, krylov, polynomial, pool, reconstruct


def split(t):
    """Columns at times zero through n-1, then the corresponding successors."""
    n = len(t)
    if n < 2 or any(
        len(row) != 2 * (n + 1)
        or any(type(x) is not int or not 0 <= x <= n ** (i % (n + 1)) for i, x in enumerate(row))
        for row in t
    ):
        raise ValueError("Malformed integer table.")
    a = Matrix(t)
    return (
        a[:, :n].row_join(a[:, n + 1 : -1]),
        a[:, 1 : n + 1].row_join(a[:, n + 2 :]),
    )


def recover(t):
    """Read the unique shift in sorted vertex order from a spanning table."""
    p, q = split(t)
    pivots = list(p.to_DM().rref()[1])
    if len(pivots) != len(t):
        raise ValueError("Columns do not span.")
    a = q[:, pivots] * p[:, pivots].inv()
    if a * p != q:
        raise ValueError("Inconsistent one-step shift.")
    return a


def canonical(system, vertices):
    """Take the least spanning table on a full shell and count its copies."""
    n = system.n
    rows = vertices.T * system.gram
    if vertices.shape != (n, n) or rows * vertices != eye(n):
        raise ValueError("Expected a full orthonormal shell.")
    steps = [rows * krylov(system.shift, vertices[:, i], n + 1) for i in range(n)]
    if not all(map(integral, steps)):
        raise ValueError("Expected a full integral shell.")
    counter = Counter()
    for u, v in product(steps, repeat=2):
        if u[:, :n].row_join(v[:, :n]).to_DM().rank() == n:
            t = tuple(sorted(tuple(map(int, row)) for row in u.row_join(v).tolist()))
            counter[t] += 1
    if not counter:
        raise ValueError("No spanning pair.")
    first = min(counter)
    return first, counter[first]


def from_matrix(a):
    """Used in comparisons against separately constructed adjacency matrices."""
    return canonical(System(eye(a.rows), a, None), eye(a.rows))


def unmarked(word):
    """Return distinct integer tables and automorphism counts from one word."""
    try:
        system = reconstruct(word)
        buckets = pool(system)
    except Rejected:
        return {}
    _, accepted = polynomial(buckets, system)
    result = {}
    for selection in accepted:
        vertices = Matrix.hstack(*(x for key in selection for _, x in buckets[key]))
        table, copies = canonical(system, vertices)
        result[table] = copies
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", type=Path)
    args = parser.parse_args()
    word = json.loads(args.word.read_text())
    for t, copies in sorted(unmarked(word).items()):
        print(json.dumps({"rows": t, "automorphisms": copies}))


if __name__ == "__main__":
    main()
