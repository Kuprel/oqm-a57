# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Generate graphs from a small set of two-level patterns.

Only sign tables, slopes and bits are input. There is no adjacency input,
graph database, eigenvalue computation or mixing-rank check. This is an
illustration, not an enumeration of the entire algebraic alphabet.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import lcm

import networkx as nx
from sympy import Matrix

# None = leave the two sign lines separate. (d,b) = take the two directions
# of [[d,b],[p*b/q,0]] in the unnormalized sign basis. Only d/b matters.
SLOPES = (None, (0, 1)) + tuple(product((1, -1), (1, 2, 3)))


def sign(row, col):
    return 1 - 2 * ((row & col).bit_count() % 2)


def table(p, q, slopes):
    """Construct a basis of the common diagonal algebra, scaled by q.

    B is stored with one row per unordered pair (including two loops)
    and one column per basis matrix. For an unpaired direction we record
    which side supports it. For a pair we record its trace and determinant.
    """
    n = p + q
    pairs = [(0, 0), (p, p)] + list(combinations(range(n), 2))
    columns, singles, planes = [], [], []
    for i in range(q):
        s = [sign(u, i) if u < p else 0 for u in range(n)]
        t = [sign(u-p, i) if u >= p else 0 for u in range(n)]
        left = [q//p * s[u] * s[v] for u, v in pairs]
        right = [t[u] * t[v] for u, v in pairs]
        if i >= p or slopes[i] is None:
            if i < p:
                singles.append((len(columns), 0))
                columns.append(left)
            singles.append((len(columns), 1))
            columns.append(right)
        else:
            d, b = slopes[i]
            planes.append((len(columns), q*d, -p*q*b*b))
            columns.append([x+y for x, y in zip(left, right)])
            columns.append([d*x + b*(s[u]*t[v] + t[u]*s[v])
                            for x, (u, v) in zip(left, pairs)])
    return pairs, Matrix(columns).T, singles, planes


def allowed(q, coeffs, singles, planes):
    """Forbid equal multipliers on intersecting supports, over the integers.

    A plane contributes a monic polynomial X^2 - trace*X + determinant.
    Two monic quadratics sharing a root either agree or have a common
    rational root given by subtracting them. No root extraction is needed.
    """
    taken = [set(), set()]
    for i, side in singles:
        z = q * coeffs[i]
        if z in taken[side]:
            return False
        taken[side].add(z)
    quadratics = []
    for i, trace, det in planes:
        x, y = q * coeffs[i], coeffs[i+1]
        if not y:
            return False
        a, b = 2*x + trace*y, x*x + trace*x*y + det*y*y
        if any(z*z - a*z + b == 0 for z in taken[0] | taken[1]):
            return False
        for c, d in quadratics:
            u, v = a-c, b-d
            if v*v - a*u*v + b*u*u == 0:
                return False
        quadratics.append((a, b))
    return True


def dot(row, bits):
    return sum(a for a, b in zip(row, bits) if b)


def outputs(p, q, slopes):
    """Extend the two marked loops by a basis in two stars, then try the bits."""
    n = p+q
    pairs, data, singles, planes = table(p, q, slopes)
    stars = [i for i, (u, v) in enumerate(pairs) if u in (0, p) or v == p]
    pivots = data[stars, :].T.rref()[1]
    if len(pivots) < n or pivots[:2] != (0, 1):
        # The two diagonal evaluations coincide, so every column is flat.
        return
    selected = [stars[i] for i in pivots]
    transform = data[selected, :].inv()[:, 2:]
    # Scale the entire interpolation by a common denominator. Every
    # completion and collision test below uses integers.
    den = lcm(*(int(v.q) for v in transform))
    coords = [list(map(int, r)) for r in (den*transform).tolist()]
    scores = [list(map(int, r)) for r in (data * (den*transform)).tolist()]
    rest = [i for i in range(2, len(pairs)) if i not in selected]
    for bits in product((0, 1), repeat=n-2):
        if any(dot(scores[i], bits) not in (0, den) for i in rest):
            continue
        if not allowed(q, [dot(row, bits) for row in coords], singles, planes):
            continue
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(e for e, row in zip(pairs, scores) if dot(row, bits) == den)
        if nx.is_connected(g):
            yield g, [pairs[i] for i in selected[2:]], bits


def patterns():
    for p, q in combinations_with_replacement((1, 2, 4), 2):
        # The constant directions must be paired for a connected output.
        for first in SLOPES[1:]:
            for rest in product(SLOPES, repeat=p-1):
                yield p, q, (first,) + rest


def generate(verbose=True):
    classes = []
    stats = Counter()
    for p, q, slopes in patterns():
        stats["patterns"] += 1
        hits = 0
        for g, pairs, bits in outputs(p, q, slopes):
            hits += 1
            stats["outputs"] += 1
            if any(nx.is_isomorphic(g, h) for h in classes):
                continue
            classes.append(g)
            if verbose:
                slope = " ".join("-" if r is None else f"{r[0]}/{r[1]}" for r in slopes)
                word = "".join(map(str, bits))
                g6 = nx.to_graph6_bytes(g, header=False).decode().strip()
                print(f"p={p} q={q} slopes=[{slope}] bits={word} graph6={g6}")
                print(f"  selected pairs {pairs}")
        stats["productive"] += bool(hits)
        stats["max"] = max(stats["max"], hits)
    if verbose:
        print(f"{stats['patterns']} sign patterns tried, {stats['productive']} with connected outputs")
        print(f"{stats['outputs']} accepted seeds, at most {stats['max']} in a single pattern")
        print(f"{len(classes)} connected isomorphism classes")
    return classes


if __name__ == "__main__":
    generate()
