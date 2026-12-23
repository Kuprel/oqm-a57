# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = []
# ///
"""Check both triples of twelve-column starts against explicit edge matrices."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "A57" / "Twelve"
H = [
    [1 if i * j == 0 or (i - j) % 11 in {1, 3, 4, 5, 9} else -1 for j in range(12)]
    for i in range(12)
]
ROWS = range(12)


def check_hadamard():
    for j in ROWS:
        assert H[j][0] == 1
        for k in ROWS:
            assert sum(H[i][j] * H[i][k] for i in ROWS) == 12 * (j == k)


def parse(n, seed):
    text = (ROOT / f"Table{int(seed)}{n}.lean").read_text(encoding="utf-8")
    tables = []
    for line in text.split("let t : List")[1:]:
        code = re.findall(r"⟨(-?\d+),(-?1),(\d+)⟩", line.split("t.getD")[0])
        assert len(code) == 2**n
        tables.append([tuple(map(int, z)) for z in code])
    assert len(tables) == 3
    row = []
    for table in tables:
        letters = "".join(
            chr((65 if s == 1 else 97) + (12 if a else 0) + j) for a, s, j in table
        )
        row.append(r"\code{" + letters + "}")
    for source in ("Questions.tex", "examples/jepa-Twelve.tex"):
        paper = (ROOT.parents[1] / source).read_text(encoding="utf-8")
        assert str(n) + "&" + "&".join(row) in paper
    return tables


def fourier_blocks(table):
    """Apply the Walsh transform, then test each eigenvector on each block."""
    m = len(table)
    answer = []
    for u in range(m):
        signs = [(-1) ** ((u & x).bit_count()) for x in range(m)]
        matrix = [
            [sum(signs[x] * table[x][i][j] for x in range(m)) for j in ROWS] for i in ROWS
        ]
        for k in ROWS:
            image = [sum(matrix[i][j] * H[j][k] for j in ROWS) for i in ROWS]
            assert all(image[i] == image[0] * H[i][k] for i in ROWS)
            answer.append(image[0])
    return answer


def build(code):
    m = len(code)
    assert all(a in {0, s} and s in {-1, 1} and k in ROWS for a, s, k in code)
    table = [
        [
            [a * (i == j) + (1 - s * H[i][k] * H[j][k]) // 2 for j in ROWS]
            for i in ROWS
        ]
        for a, s, k in code
    ]
    assert all(t in {0, 1} for z in table for row in z for t in row)
    assert all(z[i][j] == z[j][i] for z in table for i in ROWS for j in ROWS)
    wave = fourier_blocks(table)
    for u in range(m):
        for j in ROWS:
            value = sum(
                (-1) ** ((x & u).bit_count()) * (6 * s * (k == j) - a)
                for x, (a, s, k) in enumerate(code)
            )
            assert wave[u * 12 + j] == 6 * m * (u == j == 0) - value
    return table, wave


def connected(f, g, c):
    vertices = {(0, 0, 0)}
    stack = list(vertices)
    while stack:
        x, i, side = stack.pop()
        for b, table in enumerate((f, g) if side == 0 else (g, c)):
            for z, matrix in enumerate(table):
                for j, bit in enumerate(matrix[i]):
                    v = (x ^ z, j, b)
                    if bit and v not in vertices:
                        vertices.add(v)
                        stack.append(v)
    assert len(vertices) == 24 * len(f)


def blocks(values):
    seen = set()
    for a, b, d in values:
        pair = (2 * a + d, d**2 + 4 * b**2)
        assert pair[1] % 8 == 5
        assert pair not in seen
        seen.add(pair)
    assert len(seen) == len(values)
    a, b, d = values[0]
    assert d != 0
    print(f"Order {2 * len(values)}. Degrees {a + b}, {a + b + d}. Quadratics {len(seen)}.")


def iterate(start, limit):
    values = start
    while 4 * len(values) <= limit:
        m = len(values)
        assert len(set(values)) == m
        assert all(
            a % 2 and b % 2 and abs(d) in (0, 6) and 2 * abs(a) < m for a, b, d in values
        )
        new = []
        graph = []
        for p in (1, -1):
            for q in (1, -1):
                e = -1 if p == q == -1 else 1
                for a, b, d in values:
                    u, v = 2 * e * a - p, 2 * e * b - q
                    shift = 2 * m if not new else 0
                    graph.append((shift - u, shift - v, d + q))
                    new.append((u, v, d))
        blocks(graph)
        values = new


def check(n, seed):
    (f, left), (g, cross), (c, right) = map(build, parse(n, seed))
    assert all(f[0][i][i] == c[0][i][i] == 0 for i in ROWS)
    values = [(a, b, v - a) for a, b, v in zip(left, cross, right, strict=True)]
    if not seed:
        connected(f, g, c)
        for table, wave in ((f, left), (g, cross), (c, right)):
            assert all(sum(sum(z[i]) for z in table) == wave[0] for i in ROWS)
        blocks(values)
    else:
        assert all(g[0][i][i] == 0 for i in ROWS)
        start = []
        for j, (a, b, d) in enumerate(values):
            shift = len(values) // 2 if j == 0 else 0
            start.append((shift - a, shift - b, d))
        iterate(start, 100000)


if __name__ == "__main__":
    check_hadamard()
    for seed in (False, True):
        for n in (3, 4):
            check(n, seed)
