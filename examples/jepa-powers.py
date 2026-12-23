# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = []
# ///
"""Check the two-layer construction directly from its connection sets."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "A57" / "Powers"
DIRECT = {
    1: (0, 1, 2),
    2: (2, 4, 6),
    3: (42, 88, 78),
    4: (29964, 5914, 29138),
    5: (789142978, 161742372, 727039244),
}
SEED = {4: (53830, 36656, 11590), 5: (1698375554, 1815479788, 1698420866)}


def masks(source, test):
    body = (ROOT / (source + ".lean")).read_text(encoding="utf-8")
    rows = re.findall(r": " + test + r" (\d+) (\d+) (\d+) (\d+) = true", body)
    return {int(n): tuple(map(int, row)) for n, *row in rows}


def bits(n, masks):
    m = 1 << n
    assert max(masks).bit_length() <= m
    return [[w >> i & 1 for i in range(m)] for w in masks]


def walsh(t):
    a = t.copy()
    k = 1
    while k < len(t):
        for i in range(0, len(t), 2 * k):
            for j in range(i, i + k):
                a[j], a[j + k] = a[j] + a[j + k], a[j] - a[j + k]
        k *= 2
    return a


def verify(f, g, c, predicted=None):
    m = len(f)
    assert len(g) == len(c) == m
    assert not f[0] and not c[0]
    assert all(set(v) <= {0, 1} for v in (f, g, c))
    d = 1 if m == 2 else m - 2
    assert sum(f) + sum(g) == d and sum(c) + sum(g) == d + 1
    seen = set()
    for u, (a, b, h) in enumerate(zip(walsh(f), walsh(g), walsh(c), strict=True)):
        delta = h - a
        key = (a + h, delta**2 + 4 * b**2)
        assert key[1] % 8 == 5
        assert key not in seen
        seen.add(key)
        if predicted is not None:
            assert (a, b, delta) == predicted(u)
            assert a % 2 and b % 4 == (delta + 2) % 4 and abs(delta) <= 5
    print(f"Order {2 * m}. Degrees {d} and {d + 1}. Distinct irreducible blocks {len(seen)}.")


def tensor(s, flip):
    t = s * 3 + [-x for x in s]
    assert t[flip] == 1
    t[flip] = -1
    return t


def grow(n, masks, stop):
    f, g, c = bits(n, masks)
    s, t = ([1 - 2 * b for b in z] for z in (f, g))
    change = [b - a for a, b in zip(f, c, strict=True)]
    assert [i for i, d in enumerate(change) if d] == list(range(8, 16))
    assert s[0] == t[0] == 1 and sum(s) == sum(t) == 2
    assert not sum(change) and not change[0]
    while n + 2 <= stop:
        m = 1 << n
        a, b, d = map(walsh, (s, t, change))
        assert all(v % 4 == 2 and abs(v) < m for w in (a, b) for v in w)
        assert set(d) <= {-4, 0, 4}
        assert len(set(zip(a, b, d, strict=True))) == m

        def predict(u, m=m, a=a, b=b, d=d):
            j, x = divmod(u, m)
            sign = -1 if j == 3 else 1
            shift = 2 * m if u == 0 else 0
            p, q = (1 if j < 2 else -1), (1 if j % 2 == 0 else -1)
            return shift - sign * a[x] + p, shift - sign * b[x] + q, d[x] + q

        s, t = tensor(s, 2 * m), tensor(t, m)
        change += [0] * (3 * m)
        f, g = ([(1 - x) // 2 for x in z] for z in (s, t))
        c = [x + y for x, y in zip(f, change, strict=True)]
        c[m] += 1
        verify(f, g, c, predict)
        n += 2


if __name__ == "__main__":
    assert masks("Tables", "test") == DIRECT
    assert masks("Seeds", "seedTest") == SEED
    for source in ("Questions.tex", "examples/jepa-Powers.tex"):
        text = (ROOT.parents[1] / source).read_text(encoding="utf-8")
        for group in (DIRECT, SEED):
            for n, row in group.items():
                assert "&".join(map(str, (n, *row))) in text
    print("All seven binary rows match the overview, detailed tables and Lean.")
    for n, row in DIRECT.items():
        verify(*bits(n, row))
    for n, row in SEED.items():
        grow(n, row, 19)
