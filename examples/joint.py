"""Independent finite checks for Theorem J, using only integer arithmetic.

The two small matrix sizes exercise the binary substitutions and every
frequency of the restricted signs. They are tests of the identities.
The large-order examples test the size and separation estimates without
attempting to enumerate the graphs. Run with Python 3.10 or newer.
"""

from itertools import product
from random import Random

from cyclic import golay
from hadamard import code, doubled, paley12
from large import walsh


def sign(x):
    return 1 - 2 * (x & 1)


def bent(x):
    total = 0
    while x:
        total += (x & 3) == 3
        x >>= 2
    return sign(total)


def signals(m):
    """Use older bits in the least significant positions."""
    s, t = ([1, 1], [1, -1]) if m % 2 else ([1, 1, 1, -1], [1, -1, 1, -1])
    pairs = (m - 1) // 2
    for step in range(pairs):
        size = len(s)
        s = s * 3 + [-a for a in s]
        t = t * 3 + [-a for a in t]
        s[size] *= -1
        t[(3 if step in (0, pairs - 1) else 2) * size] *= -1
    assert sum(s) == 2 and sum(t) == 6
    return s, t


def portion(word):
    yield 0
    for k in range(word.bit_length()):
        if (word >> k) & 1:
            size = 4 ** (k + 2)
            yield from range(size, 2 * size)


def columns(rows):
    """Compare the actual 0/1 matrix action on each column with the formula."""
    h = len(rows)
    cols = list(zip(*rows, strict=True))
    assert cols[0] == (1,) * h
    for k in range(1, h):
        u = cols[k]
        for s in (-1, 1):
            a = [
                [(1 + s * (2 * (x == y) - u[x] * u[y])) // 2 for y in range(h)]
                for x in range(h)
            ]
            assert all(a[x][y] == a[y][x] in (0, 1) for x in range(h) for y in range(h))
            for i, v in enumerate(cols):
                expected = (h * (i == 0) + s * (2 - h * (i == k))) // 2
                assert [
                    sum(x * y for x, y in zip(row, v, strict=True)) for row in a
                ] == [expected * x for x in v]


def restricted(f, r, words):
    tag_size = 1 << r
    owner = [1] * len(f)
    for i, word in enumerate(words[2:], 2):
        for z in portion(word):
            x = z * tag_size + i
            assert owner[x] == 1 and f[x] == f[i] * bent(z)
            owner[x] = i
    spectrum = [
        walsh([x if j == i else 0 for x, j in zip(f, owner, strict=True)])
        for i in range(len(words))
    ]
    base = walsh(f)
    for q, total in enumerate(base):
        assert sum(a[q] for a in spectrum) == total and spectrum[0][q] == 0
        assert total % 4 == 2
        assert 2 * max(abs(a[q]) for a in spectrum) < len(f)
        above = q >> r
        for i, word in enumerate(words[2:], 2):
            mag = 1
            for k in range(word.bit_length()):
                pivot = 4 ** (k + 2)
                eta = sign(above // pivot) * bent(above % pivot)
                mag += (word >> k & 1) * 2 ** (k + 2) * eta
            assert mag % 4 == 1
            assert spectrum[i][q] == mag * f[i] * sign((i & q).bit_count())
    return spectrum


def identities(rows):
    columns(rows)
    h = len(rows)
    b = (h - 1).bit_length()
    ell = (b + 2) // 3
    m = b + 2 * (ell + 2)
    words = [((i * 37 + 9) % 2 ** (3 * ell)) for i in range(h)]
    a, c, e = [[(x >> (t * ell)) % (1 << ell) for x in words] for t in range(3)]
    s, t = signals(m)
    x, y = restricted(s, b, a), restricted(t, b, c)
    # Column 1 uses a word beginning with zero. Ordinary words begin with one.
    shifts = [0, e[1]] + [(1 << ell) + z for z in e[2:]]
    for eta in product((-1, 1), repeat=ell + 2):
        amplitudes = [0] + [abs(code(z, ell + 1, eta)) for z in shifts[1:]]
        assert all(v % 2 for v in amplitudes[1:])
        for q in range(1 << m):
            keys = {(abs(x[i][q]), abs(y[i][q]), amplitudes[i]) for i in range(h)}
            assert len(keys) == h
    print(
        f"h={h}: checked all {1 << m} signal frequencies and all signs of the shift code."
    )


def longer(u, v):
    a, b = golay(10)
    c = [(x + y) // 2 for x, y in zip(a, b, strict=True)]
    e = [(x - y) // 2 for x, y in zip(a, b, strict=True)]
    paired = list(zip(u, v, strict=True))
    return (
        [c[i] * s + e[i] * t for i in range(10) for s, t in paired],
        [-e[9 - i] * s + c[9 - i] * t for i in range(10) for s, t in paired],
    )


def verify_composition():
    count = 0
    for a in range(4):
        u, v = golay(2**a)
        for b in range(1, 4):
            u, v = longer(u, v)
            n = 2**a * 10**b
            assert len(u) == len(v) == n and set(u + v) == {-1, 1}
            # Count disagreements directly by XOR of packed signs.
            x, y = (sum((s < 0) << i for i, s in enumerate(row)) for row in (u, v))
            for k in range(1, n):
                mask = (1 << (n - k)) - 1
                dx = ((x ^ (x >> k)) & mask).bit_count()
                dy = ((y ^ (y >> k)) & mask).bit_count()
                assert dx + dy == n - k
                count += 1
    print(
        f"Golay products: all {count} nonzero positive lags passed through length 8000."
    )


def chunks(u, k):
    """Group the bits from position k into fours as on page 32."""
    out = []
    base = (0, 1, 2, 4, 5, 8, 10)
    while u:
        x, y = next((x, y) for x in base for y in base if x + y == u % 16)
        out.extend(v << k for v in (x, y) if v)
        u >>= 4
        k += 4
    return out


def cover(m, w):
    g = m.bit_length()
    t = 1 << w
    k = t + 1
    v = m >> k
    low = m % (1 << k)
    lengths = [1 << i for i in (0, 1) if low >> i & 1] + chunks(low >> 2, 2)
    assert all(x % 4 == 0 for x in lengths if x > 2)
    modulus = 4 * t
    residues = {pow(5, i, modulus): i for i in range(t)}
    assert set(residues) == set(range(1, modulus, 4))
    while v.bit_length() > 3 * t:
        if v % 2 == 0:
            v >>= 1
            k += 1
            continue
        e = v & 2
        i = residues[(v - e) % modulus]
        cost = 5**i
        assert i < k and cost + e <= v and (v - cost - e) % modulus == 0
        lengths.append(cost << k)
        if e:
            lengths.append(e << k)
        k += w + 2
        v = (v - cost - e) // modulus
    lengths.extend(chunks(v, k))
    assert sum(lengths) == m
    for size in lengths:
        if size == 1:
            continue
        # Check that every pair length has the advertised factorization.
        n = size // 2
        while n % 10 == 0:
            n //= 10
        assert n > 0 and n & (n - 1) == 0
    assert 2 * len(lengths) - (m & 1) <= 4 * (g // (w + 2)) + 4 * t + 6


def check_sizes():
    rng = Random(57)
    for w in range(10):
        for g in (1, 5, 19, 51, 123, 512, 4096):
            for m in (2**g - 1, rng.getrandbits(g)):
                cover(m, w)
    for b in range(50, 10001):
        ell = (b + 2) // 3
        for j in range(4):
            m = b + 2 * (ell + 2) + j
            assert m // 2 + 4 <= b - 1
            assert m + 4 - (2 * ell + 5) >= b
            assert 2 * (4 * 2**ell + 1) < 2 ** (2 * ell + 4)
        assert 2 + 2 * ((b + 3) // 3 - ell) in (2, 4)
    print(
        "Sparse expansion: 140 tests. Layout inequalities passed at b=50 through 10000."
    )


if __name__ == "__main__":
    identities(paley12())
    identities(doubled(paley12()))
    verify_composition()
    check_sizes()
