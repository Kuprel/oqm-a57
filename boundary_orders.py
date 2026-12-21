# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["sympy==1.14.0", "gmpy2==2.2.1"]
# ///
"""Enumerate moment records from the order, with exact pruning.

No graph files, vertex labellings or unknown adjacency rows are used.
Run uv run boundary_orders.py --through 6. Time grows very rapidly.
See BOUNDARY.md for the integer ranges and completeness argument.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, isqrt

from gmpy2 import mpq as Q

from boundary import Rejected, polynomial, pool, realize, reconstruct


def first(n):
    """All possible H_1, H_2 after orienting the extreme degrees low to high."""
    m = n - 2
    for degrees in combinations_with_replacement(range(1, n), n):
        d, f = degrees[0], degrees[-1]
        total = sum(degrees)
        if total % 2 or total < 2 * (n - 1):
            continue
        other = degrees[1:-1]
        norm = sum(i * i for i in degrees)
        for e in (0, 1):
            i, j = d - e, f - e
            if j > m:
                continue
            h1 = ((0, e, d), (e, 0, f), (d, f, total))
            for c in range(max(0, i + j - m), i + 1):
                for u in range(e * f + sum(other[:i]), e * f + sum(other[m - i :]) + 1):
                    for v in range(e * d + sum(other[:j]), e * d + sum(other[m - j :]) + 1):
                        yield h1, ((d, c, u), (c, f, v), (u, v, norm))


def floor_sqrt(u):
    return isqrt(u.numerator // u.denominator)


def interval(offset, radius2, even):
    """Nonnegative integers k with (k-offset)^2 <= radius2."""
    a, b = offset.numerator, offset.denominator
    radius = floor_sqrt(radius2 * b * b)
    lo, hi = max(0, -((radius - a) // b)), (a + radius) // b
    return range(lo + (lo % 2) if even else lo, hi + 1, 2 if even else 1)


def read(n, L, g, c):
    """Walk counts using the orthogonal coordinates of the completed shift."""
    p = [[*row, *([Q(0)] * (n - len(row)))] for row in L[:3]]
    t = [[row[j] / g[j] for j in range(n)] for row in c]
    cur = p
    power = t
    w = []
    for k in range(2 * n):
        row = []
        for i in range(3):
            for j in range(i, 3):
                u = sum(p[i][l] * g[l] * cur[j][l] for l in range(i + 1))
                if u.denominator != 1 or not 0 <= u <= (n - 1) ** k * (n if i == j == 2 else 1):
                    return
                a = int(u)
                if i == j and k % 2 and a % 2:
                    return
                row.append(a)
        w.append(tuple(row))
        if 3 <= k <= n:
            # Every return vector lies on the segment between the marked
            # returns. Nonconstant degrees determine its interpolation weights.
            power = [[sum(x[i] * t[i][j] for i in range(n)) for j in range(n)] for x in power]
            tr = sum(power[i][i] for i in range(n))
            if tr.denominator != 1 or (k == 3 and tr % 6):
                return
            d, f = w[2][0], w[2][3]
            a, b = row[0], row[3]
            if d != f:
                if (tr - n * a) * (f - d) != (w[1][5] - n * d) * (b - a):
                    return
            elif not n * min(a, b) <= tr <= n * max(a, b):
                return
        elif k == 2:
            power = [[sum(x[i] * t[i][j] for i in range(n)) for j in range(n)] for x in t]
        cur = [[sum(x[i] * t[i][j] for i in range(n)) for j in range(n)] for x in cur]
    return tuple(w)


def records(n, h1, h2, stats):
    """Extend a basis of integral walks using the trace and energy budget.

    B_i = sum_k L_ik P_k in the orthogonal Gram-Schmidt basis P.
    The P_k have squared norms g_k. Column j of c records <P_k,T P_j>.
    When T B_j adds one dimension, its perpendicular component is P_new.
    """
    one, zero = Q(1), Q(0)
    L = [[one], [zero, one], [one, one, one]]
    g = [one, one, Q(n - 2)]
    c = []
    sources = []

    def visit(j, trace, energy):
        r = len(g)
        if j == r:
            if r == n and trace == energy == 0:
                stats["shifts"] += 1
                w = read(n, L, g, c)
                if w:
                    yield w
            return
        # psi[k] = <P_k, T B_j>. The entries before j follow by symmetry.
        col = [c[i][j] for i in range(j)]
        known = [sum((L[j][i] * c[i][k] for i in range(j)), zero) for k in range(r)]
        psi = [known[k] + col[k] for k in range(j)]

        def row(k, tr, room):
            if k == r:
                norm = sum(x * x / d for x, d in zip(psi, g))
                mincost = tr * tr / (n - j - 1) if n - j > 1 else zero
                # The norm of the next integral probe is also integral.
                # When no dimension remains its residual must be zero.
                bound = (room - mincost) * g[j] / 2 if r < n else zero
                if j < 3:
                    lengths = (h2[j][j],)
                else:
                    lengths = range(-(-norm // 1), (norm + bound) // 1 + 1)
                for length in lengths:
                    residual = length - norm
                    if residual < 0 or residual > bound:
                        continue
                    if j < 3 and residual > 0:
                        sources.append(j)
                    c.append(col.copy())
                    if residual:
                        L.append([x / d for x, d in zip(psi, g)] + [one])
                        g.append(residual)
                        for i, v in enumerate(c):
                            v.append(residual if i == j else zero)
                    yield from visit(j + 1, tr, room - 2 * residual / g[j])
                    if residual:
                        L.pop()
                        g.pop()
                        for v in c:
                            v.pop()
                        if j < 3:
                            sources.pop()
                    c.pop()
                return
            offset = known[k] + sum(L[k][i] * psi[i] for i in range(k))
            if j < 3:
                values = (h1[j][k] if k < 3 else h2[j][sources[k - 3]],)
            else:
                values = interval(offset, room * g[k] * g[j] / (1 if k == j else 2), k == j)
            for z in values:
                x = z - offset
                next_room = room - x * x * (1 if k == j else 2) / (g[k] * g[j])
                if next_room < 0:
                    continue
                next_trace = tr - (x / g[j] if k == j else zero)
                if next_trace**2 > (n - j - 1) * next_room:
                    continue
                col.append(x)
                psi.append(known[k] + x)
                yield from row(k + 1, next_trace, next_room)
                psi.pop()
                col.pop()

        yield from row(j, trace, energy)

    yield from visit(0, zero, Q(h1[2][2]))


def flip(word):
    return tuple((d, b, e, a, c, f) for a, b, c, d, e, f in word)


def from_order(n):
    stats = Counter()
    seen, hits = set(), {}
    if n < 3:
        return stats, hits
    for seed in dict.fromkeys(first(n)):
        stats["prefixes"] += 1
        for w in records(n, *seed, stats):
            if w in seen:
                continue
            seen.add(w)
            stats["words"] += 1
            try:
                s = reconstruct(w)
                buckets = pool(s)
            except Rejected:
                continue
            stats["profiles"] += 1
            poly, _ = polynomial(buckets, s)
            if n not in poly:
                continue
            for word in {w, flip(w)}:
                if word in hits:
                    continue
                t = reconstruct(word)
                b = pool(t)
                _, terms = polynomial(b, t)
                hits[word] = [realize(t, b, u) for u in terms]
                assert len(hits[word]) == poly[n]
    return stats, hits


def counts(n, hits):
    marked = sum(map(len, hits.values()))
    labelled = sum(
        Q(factorial(n), 2 * levels.count(0) * levels.count(1))
        for values in hits.values()
        for _, _, levels in values
    )
    assert int(labelled) == labelled
    return len(hits), marked, int(labelled)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=6)
    args = parser.parse_args()
    print("n  prefixes  shifts  words  profiles  productive  marked  labelled")
    for n in range(1, args.through + 1):
        stats, hits = from_order(n)
        print(
            n,
            *(stats[k] for k in ("prefixes", "shifts", "words", "profiles")),
            *counts(n, hits),
            flush=True,
        )


if __name__ == "__main__":
    main()
