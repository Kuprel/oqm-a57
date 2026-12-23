# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check the order-20 data, all three sorted certificates and eight graph orders.

Only the standard library is needed. All comparisons use integers. The
infinite induction and the time average are proved separately in Lean.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "".join(
    (ROOT / f"A57/Twenty/Table0{bits}.lean").read_text(encoding="utf-8") for bits in (4, 5)
)
P = 20


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_table(name, words):
    data = SOURCE.split(f"def {name} :", 1)[1].split("t.getD", 1)[0]
    marks = [tuple(map(int, t)) for t in re.findall(r"⟨(-?\d+),(-?1),(\d+)⟩", data)]
    check(len(marks) == words, name)
    check(all(e in (0, s) and k in range(P) for e, s, k in marks), name)
    check(marks[0][1] - 2 * marks[0][0] == 1, f"diagonal of {name}")
    return marks


def printed(table):
    letters = "".join(chr((65 if s == 1 else 97) + j) for _, s, j in table)
    mask = sum((e != 0) << z for z, (e, _, _) in enumerate(table))
    return letters, f"{mask:0{len(table) // 4}X}"


def check_printed(small, tables):
    overview = (ROOT / "Questions.tex").read_text(encoding="utf-8")
    details = (ROOT / "examples/jepa-Twenty.tex").read_text(encoding="utf-8")
    for label, table in zip(("S", "T", "R_0"), small, strict=True):
        letters, mask = printed(table)
        check(rf"\code{{{letters} {mask}}}" in overview, f"Small {label} in overview")
        row = rf"${label}$ & \code{{{letters}}} & \code{{{mask}}}"
        check(row in details, f"Small {label} in details")
    for label, table in zip(("S", "T", "R", "R_0"), tables, strict=True):
        letters, mask = printed(table)
        row = rf"${label}$ & \code{{{letters}}} & \code{{{mask}}}"
        check(row in overview and row in details, f"Printed row {label}")


def spectrum(table):
    """Half-eigenvalues of the sign table in the Walsh and column basis."""
    return [
        sum(
            (-1) ** (z & u).bit_count() * (10 * s * (j == k) - e)
            for z, (e, s, j) in enumerate(table)
        )
        for u in range(len(table))
        for k in range(P)
    ]


def check_path(name, keys):
    data = SOURCE.split(f"def {name} :", 1)[1].split("]", 1)[0]
    path = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+)\)", data)]
    expected = [divmod(i, P) for i in sorted(range(len(keys)), key=keys.__getitem__)]
    check(path == expected and len(set(keys)) == len(keys), f"Invalid ordering in {name}")


def check_graph(tables, expected):
    """Build adjacency lists from the signs and traverse the direct graph."""
    words = len(tables[0])
    size = P * words
    squares = {a * a % 19 for a in range(1, 19)}
    source = (ROOT / "Witness/Twenty.lean").read_text(encoding="utf-8")
    residues = source.split("% 19 ∈ [", 1)[1].split("]", 1)[0]
    check(set(map(int, residues.split(","))) == squares, "Paley residues")
    h = [
        [1 if i * j == 0 or (i - j) % 19 in squares else -1 for j in range(P)]
        for i in range(P)
    ]
    for i in range(P):
        for j in range(P):
            check(sum(row[i] * row[j] for row in h) == P * (i == j), "Paley matrix")
    adj = [[] for _ in range(2 * size)]
    for layer in range(2):
        for other in range(2):
            for z, (e, s, col) in enumerate(tables[layer + other]):
                for i in range(P):
                    for j in range(P):
                        bit = (1 - s * h[i][col] * h[j][col]) // 2 + e * (i == j)
                        check(bit in (0, 1), "nonbinary edge")
                        if bit:
                            for x in range(words):
                                u = layer * size + P * x + i
                                v = other * size + P * (x ^ z) + j
                                check(u != v, "loop")
                                adj[u].append(v)
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        check(len(adj[u]) == expected[u // size], "degree")
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    check(len(seen) == len(adj), "disconnected direct graph")


def graph_keys(triples):
    m = len(triples)
    keys = []
    for i, (x, y, d) in enumerate(triples):
        offset = m // 2 if i == 0 else 0
        a, b = offset - x, offset - y
        if i == 0:
            degrees = (a + b, a + b + d)
        disc = d * d + 4 * b * b
        check(disc % 8 == 5, f"discriminant at column {i}")
        keys.append((2 * a + d, disc))
    check(len(set(keys)) == m, "repeated quadratic")
    print(f"Order {2 * m}. Degrees {degrees[0]}, {degrees[1]}. Quadratics {m}.")
    return keys, degrees


def check_seed(seed):
    check(len(set(seed)) == len(seed), "repeated seed triple")
    check(
        all(
            x % 2 and y % 2 and 2 * abs(x) < len(seed) and d in (0, 10, -10)
            for x, y, d in seed
        ),
        "invalid seed",
    )


def check_direct(tables, path):
    """Compare the ordered keys, then build the graph from the same tables."""
    first, cross, second = map(spectrum, tables)
    triples = [(x, y, x - z) for x, y, z in zip(first, cross, second, strict=True)]
    keys, degrees = graph_keys(triples)
    check_path(path, keys)
    check_graph(tables, degrees)
    text = " ".join((ROOT / "examples/jepa-Twenty.tex").read_text(encoding="utf-8").split())
    statement = f"are ${degrees[0]}$ and ${degrees[1]}$ at order ${2 * len(keys)}$."
    check(statement in text, "printed degrees")
    print(f"Connected direct graph. The sorted list of {len(keys)} keys verified.")


def main():
    small = [read_table(name, 16) for name in ("base4L", "base4M", "base4R")]
    left, cross, right, direct = (
        read_table(name, 32) for name in ("seed5L", "seed5M", "seed5R", "direct5R")
    )
    check_printed(small, (left, cross, right, direct))
    check_direct(small, "base4Path")
    check(
        direct == [(e + (z == 6), s, j) for z, (e, s, j) in enumerate(right)],
        "direct matching",
    )
    a, b, c = map(spectrum, (left, cross, right))
    seed = [(x, y, x - z) for x, y, z in zip(a, b, c, strict=True)]
    check_seed(seed)
    check_path("seed5Path", seed)
    check_direct((left, cross, direct), "direct5Path")
    for _ in range(3):
        graph_keys(
            [
                (x - s * (y - 1), y + s * (x - 1), d + s)
                for s in (1, -1)
                for x, y, d in seed
            ]
        )
        lifted = [
            (2 * t * x - p, 2 * t * y - q, d, q)
            for p in (1, -1)
            for q in (1, -1)
            for t in [-1 if p == q == -1 else 1]
            for x, y, d in seed
        ]
        graph_keys([(x, y, d + q) for x, y, d, q in lifted])
        seed = [(x, y, d) for x, y, d, _ in lifted]
        check_seed(seed)
    print("Odd part five checks passed.")


if __name__ == "__main__":
    main()
