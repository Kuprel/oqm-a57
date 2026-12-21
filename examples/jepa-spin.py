"""Exact checks of the real blocks and products, using plain integer arithmetic."""

from itertools import combinations, product
from math import gcd, isqrt, prod


def mul(a, b):
    aa, ab, ac, ad = a
    ba, bb, bc, bd = b
    return (aa * ba + ab * bc, aa * bb + ab * bd, ac * ba + ad * bc, ac * bb + ad * bd)


def trans(a):
    x, y, z, w = a
    return x, z, y, w


def test(r):
    size = 1 << (r - 1)
    shifts = [size - 1] + [1 << i for i in range(r - 1)]
    assert len(set(shifts)) == r and 0 not in shifts
    slopes = [1 << (2 << i) for i in range(r)]
    squares = [a * a + 1 for a in slopes]
    assert all(gcd(a, b) == 1 for a, b in combinations(squares, 2))
    assert all(isqrt(a) ** 2 != a for a in squares)

    def matrix(j, i, u):
        t = u * slopes[i]
        if i == 0:
            return 1, t, t, -1
        if j & shifts[i]:
            t = -t
        return 1, -t, t, 1

    values = set()
    for j in range(size):
        x, y = 1, slopes[0]
        for i in range(1, r):
            p = slopes[i] * (-1 if j & shifts[i] else 1)
            x, y = x - y * p, x * p + y
        values.update((x, -x))
        assert x * x + y * y == prod(squares)
        for u in (-1, 1):
            for i in range(r):
                a = matrix(j, i, u)
                assert matrix(j ^ shifts[i], i, u) == trans(a)
                assert mul(a, trans(a)) == (squares[i], 0, 0, squares[i])
                for b in range(i):
                    assert mul(a, matrix(j ^ shifts[i], b, u)) == mul(
                        matrix(j, b, u), matrix(j ^ shifts[b], i, u)
                    )
            m = (1, 0, 0, 1)
            k = j
            for i in range(r):
                m = mul(m, matrix(k, i, u))
                k ^= shifts[i]
            assert k == j
            assert m == (x, u * y, u * y, -x)
    assert len(values) == 2 * size
    for s in product((0, 1), repeat=r):
        offset = 0
        for a, on in zip(shifts, s):
            if on:
                offset ^= a
        assert (offset == 0) == (max(s) == min(s))
    print(
        r,
        "axes,",
        len(values),
        "different coordinates, maximum bits",
        max(abs(x).bit_length() for x in values),
        flush=True,
    )


def sign(x):
    return (-1) ** (x.bit_count() & 1)


def val(x):
    assert x
    return (x & -x).bit_length() - 1


def bent(x, a):
    return sign((x >> a) & x & ((1 << a) - 1))


def transform(data):
    row = list(data)
    assert len(row).bit_count() == 1
    r = 1
    while r < len(row):
        for i in range(len(row)):
            if not i & r:
                a, b = row[i], row[i + r]
                row[i], row[i + r] = a + b, a - b
        r *= 2
    return row


def masks():
    # All frequencies of the short masks, including zero.
    for a in range(1, 7):
        vec = [bent(x, a) for x in range(4**a)]
        assert transform(vec) == [x << a for x in vec]
        assert {val(x) for x in transform([(1 + x) // 2 for x in vec])} == {a - 1}
        for b in range(a + 1):
            data = [bent(x >> b, a - b) for x in range(1 << (2 * a - b))]
            for q, v in enumerate(transform(data)):
                assert abs(v) == (1 << a if q % (1 << b) == 0 else 0)
        vec = [sign(x & 1) * bent(x >> 1, a - 1) for x in range(1 << (2 * a - 1))]
        assert list(map(abs, transform(vec))) == [(q & 1) << a for q in range(len(vec))]
    print("Checked all frequencies of the short Walsh masks through six pairs.")


def sign_matrices():
    # A small realization isolates the sign formula from the size bounds.
    # Ternary masks live on disjoint sets avoiding zero. The label transform
    # uses an independent sum over displacements and Hadamard coordinates.
    n, h = 32, 4
    masks = [[0] * n for _ in range(8)]
    for y in range(1, n):
        masks[y % 8][y] = sign(7 * y + 3)
    back = [sum(m[y] for m in masks) or 1 for y in range(n)]
    tv = transform(back)
    responses = [transform(m) for m in masks]
    for mode in range(4):

        def active(j, mode=mode):
            return j < 2 or mode == 1 + (j - 2) // 2

        def tile(j, x, y):
            return int(x == y) if j < 2 else (1 - sign((x ^ y) & (1 + j % 3))) // 2

        def gain(j, k):
            return 1 if j < 2 else h // 2 * ((k == 0) - (k == 1 + j % 3))

        def entry(a, z, x, y):
            f = sign(a) * (back[z] - 2 * (z == 0 and x == y))
            return (
                f
                if a
                else f
                - 2
                * sum(m[z] * tile(j, x, y) for j, m in enumerate(masks) if active(j))
            )

        for x in range(h):
            entries = [
                entry(a, z, x, y) for a, z, y in product(range(2), range(n), range(h))
            ]
            assert all(abs(v) == 1 for v in entries)
            assert entries == [
                entry(a, z, y, x) for a, z, y in product(range(2), range(n), range(h))
            ]
            observed = transform(entries)
            for c, q, k in product(range(2), range(n), range(h)):
                baseline = c * (2 * h * (k == 0) * tv[q] - 4)
                taps = sum(
                    w[q] * gain(j, k) for j, w in enumerate(responses) if active(j)
                )
                assert observed[(c * n + q) * h + k] == sign(x & k) * (
                    baseline - 2 * taps
                )
    print("Checked symmetric sign matrices and every column response on 256 labels.")


def read_test():
    # Three two-bit groups and two small tensor factors. Signs at nonzero
    # frequencies vary by term. This tests the decoding, independently
    # of the separate support-packing proof for the large graph.
    from random import Random

    rng = Random(1729)
    h = (8, 4)
    centers = (5, 1)
    count = 0
    for _ in range(4):
        seen = set()
        for q in range(64):

            def oriented(b, q=q):
                return (-1) ** b if not q else rng.choice((-1, 1))

            word = 0
            corrections = []
            for j in range(3):
                x = (q >> (2 * j)) & 3
                word += (oriented(0) + (x == 0) * oriented(1)) << (2 + 2 * j)
                corrections.append(
                    sum(oriented(0) << (20 + 2 * b) for b in range(2) if x >> b & 1)
                )
            assert not word if q == 0 else 2 <= val(word) < 8
            lists = []
            for j, order in enumerate(h):
                for side in (0, 1):
                    low = []
                    high = []

                    def key(k, side=side):
                        return 2 * (k // 4) + ((k >> side) & 1)

                    for k in range(order):
                        used = key(k) != key(centers[j])
                        a = (k >> (1 - side)) & 1
                        low.append(
                            used * oriented(a) << (10 + 2 * j + side - val(order // 2))
                        )
                        high.append(
                            used
                            * sum(
                                oriented(a) << (20 + 2 * b)
                                for b in range(3)
                                if ((key(k) << 1) | 1) >> b & 1
                            )
                        )
                    if not q:
                        assert sum(low) == sum(high) == 0
                    lists.append((j, low, high))
            v = rng.randint(-1000, 1000)
            for c, k1, k2 in product(range(2), range(h[0]), range(h[1])):
                k = (k1, k2)
                small = word
                high_terms = corrections[:]
                for j, low, high in lists:

                    def tap(f, j=j, k=k):
                        return (h[j] // 2) * ((k[j] == centers[j]) * sum(f) - f[k[j]])

                    small += tap(low)
                    high_terms.append(tap(high))
                base = c * (2 * prod(h) * (k == centers) * v - 4) - 2 * small
                readings = tuple(abs(base - 2 * u) for u in [0] + high_terms)
                if not c and not q and k == centers:
                    assert not any(readings)
                else:
                    assert all(readings) and val(base) < 20
                assert readings not in seen
                seen.add(readings)
            count += 2 * prod(h)
    print(
        f"Separated all labels in four scaled tests, {count} frequency tuples in total."
    )


def exponents():
    for t in (1, 2, 4, 16, 46, 92, 101):
        a, b = (t + 40) * (t + 7) + 1, t * (t + 1)
        assert (a + 1 - b) * t <= 46 * (a + 1)
        for ell in (40 + 2 * t, 55 + 2 * t):
            marker = 4 * ((1 << ell) + 2 * (ell + 1) + 2) + 1
            initial = 100 + 2 * (t + 2) * (t + 1) + 4 * 2**t + 7 + 3 * marker + 2 + ell
            for u in (initial, initial + 1, initial * 2):
                m = (t + 2) * u
                s = 4 * (m // (t + 2)) + 4 * 2**t + 6
                g = m + s + 1
                assert 2 * m * (t + 1) <= u * u
                assert g >= max(100, 2 * t) and 40 * g >= 3 * marker + 2
                assert (t + 40) * g + marker + ell + 2 <= a * u
                assert (m - u) * t == b * u
    print("Checked the order bounds and exponent comparison for seven factor counts.")


if __name__ == "__main__":
    for r in range(3, 11):
        test(r)
    masks()
    sign_matrices()
    read_test()
    exponents()
