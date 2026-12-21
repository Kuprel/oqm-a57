# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Check the raw census output by trace moments, without canonical labels."""

import argparse
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def graph6(data, n):
    assert data[0] == 63 + n and all(63 <= x <= 126 for x in data)
    assert len(data) == 1 + (n * (n - 1) // 2 + 5) // 6
    bits = iter((x - 63) >> j & 1 for x in data[1:] for j in reversed(range(6)))
    nbr = [[] for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if next(bits):
                nbr[i].append(j)
                nbr[j].append(i)
    assert not any(bits)
    seen, stack = {0}, [0]
    while stack:
        for v in nbr[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == n
    return nbr


def distinct(nbr):
    """Rank of the Gram matrix on I,A,...,A^(n-1) for the trace pairing."""
    n = len(nbr)
    a = [[int(i == j) for j in range(n)] for i in range(n)]
    trace = [n]
    for _ in range(2 * n - 2):
        a = [[sum(row[i] for i in v) for v in nbr] for row in a]
        trace.append(sum(row[i] for i, row in enumerate(a)))
    h = [trace[i : i + n] for i in range(n)]
    denom = 1
    for k in range(n):
        p = h[k][k]
        if p == 0:
            return k
        assert p > 0
        for i in range(k + 1, n):
            for j in range(k + 1, i + 1):
                q, r = divmod(p * h[i][j] - h[i][k] * h[j][k], denom)
                assert not r
                h[i][j] = q
        denom = p
    return n


def check(path, n, total):
    raw = path.read_bytes().splitlines()
    assert len(raw) == total
    counts = Counter(distinct(graph6(row, n)) for row in raw)
    assert not counts[n], "A survivor has simple spectrum"
    print(f"Order {n}, {len(raw)} records, none with simple spectrum.")
    print("Records by number of distinct eigenvalues", sorted(counts.items()))
    return raw


def rank_check(raw, n, classes):
    # Deduplication saves time. The moment check above uses every record.
    sys.path.insert(0, str(ROOT))
    from sympy import Matrix

    from check import polynomial, spectral_rank

    labels = subprocess.run(
        [os.environ.get("LABELG", "labelg"), "-q"],
        input=b"\n".join(raw) + b"\n",
        stdout=subprocess.PIPE,
        check=True,
    ).stdout.splitlines()
    assert len(labels) == len(raw)
    unique = sorted(set(labels))
    assert len(unique) == classes
    ranks = Counter()
    for label in unique:
        nbr = graph6(label, n)
        a = Matrix([[int(j in row) for j in range(n)] for row in nbr])
        m = polynomial(a).sqf_part()
        assert m.degree() == distinct(nbr)
        ranks[spectral_rank(a, m)] += 1
    print(f"{len(unique)} canonical graphs. Exact ranks", sorted(ranks.items()))
    assert not ranks[2], "An example needs review"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The consistency tests use assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rank", action="store_true", help="also run labelg and exact spectral ranks"
    )
    options = parser.parse_args()
    for order, count, classes in [(12, 2752, 1491), (13, 1440, 164)]:
        records = check(ROOT / "output" / f"jepa-order{order}.g6", order, count)
        if options.rank:
            rank_check(records, order, classes)
    print("Order 12 and 13 survivor checks passed.")
