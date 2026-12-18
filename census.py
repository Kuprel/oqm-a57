# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Exact second stage of the connected graph census. Run uv run census.py."""
from collections import Counter
from pathlib import Path

import networkx as nx
from sympy import Matrix, eye, factor

from check import deletion_criterion, polynomial, spectral_rank, walk_criterion

DATA = Path(__file__).resolve().parent / "output"


def winners():
    """The nine graph6 representatives, read from the independent census."""
    for line in (DATA / "census.txt").read_text().splitlines():
        if line.startswith("graph6 "):
            yield line.split()[1]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep all checks enabled.")
    counts = {}
    for line in (DATA / "counts.txt").read_text().splitlines():
        n, total, kept = map(int, line.split())
        counts[n] = total, kept
    assert list(counts) == list(range(1, 12))
    lines = (DATA / "candidates.g6").read_bytes().splitlines()
    assert len(lines) == len(set(lines))
    seen, hit, repeated = Counter(), Counter(), Counter()
    details = []
    for line in lines:
        g = nx.from_graph6_bytes(line)
        n = len(g)
        assert nx.is_connected(g)
        seen[n] += 1
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        # Recheck the necessary screen for every survivor, including constant returns.
        powers = [eye(n)]
        for _ in range(1, n):
            powers.append(powers[-1] * a)
        cols = Matrix([list(p.diagonal()) for p in powers])
        assert cols.to_DM().rank() <= 2
        char = polynomial(a)
        rank = spectral_rank(a, char.sqf_part())
        if rank == 2:
            assert walk_criterion(a, char) and deletion_criterion(a, char)
            hit[n] += 1
            if not char.is_sqf:
                repeated[n] += 1
            branch = "simple" if char.is_sqf else "repeated"
            details.append(f"graph6 {line.decode()}  n={n}  {branch}  {factor(char.as_expr())}")

    print("n    connected    screened in    rank two    with a repeated eigenvalue")
    for n, (total, kept) in counts.items():
        assert seen[n] == kept
        print(f"{n:2} {total:12} {seen[n]:14} {hit[n]:11} {repeated[n]:10}")
    total = sum(c[0] for c in counts.values())
    print(f"All {total:,} connected isomorphism classes through order 11")
    print(f"Exact rank for {seen.total()} survivors, {hit.total()} hits, {repeated.total()} repeated")
    print(*details, sep="\n")
    assert (total, seen.total(), hit.total(), repeated.total()) == (1018690329, 566, 9, 1)


if __name__ == "__main__":
    main()
