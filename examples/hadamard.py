"""Independent checks for the change of order in Theorem H.

The large spaces are handled as aligned intervals. A scaled-down model
also constructs every signed support and directly transforms all of them.
No Hadamard existence theorem is assumed by these tests.
"""

from itertools import product
from math import prod


def sign(x):
    return -1 if x % 2 else 1


def bit(x, i):
    return (x >> i) & 1


def binary_exponent(x):
    return (x & -x).bit_length() - 1


def paley12():
    squares = {x * x % 11 for x in range(1, 11)}
    result = [[1] * 12]
    for i in range(11):
        result.append([1] + [1 if (i - j) % 11 in squares else -1 for j in range(11)])
    return result


def doubled(rows):
    return [row + row for row in rows] + [row + [-x for x in row] for row in rows]


def check_matrices(rows):
    """Check the normalized column basis and both possible edge matrices."""
    n = len(rows)
    cols = list(zip(*rows, strict=True))
    assert cols[0] == (1,) * n
    for i, u in enumerate(cols):
        for j, v in enumerate(cols):
            assert sum(x * y for x, y in zip(u, v, strict=True)) == n * (i == j)
        if not i:
            continue
        for s in (-1, 1):
            a = [[(1 + s * x * y) // 2 for y in u] for x in u]
            assert all(a[p][q] == a[q][p] in (0, 1) for p in range(n) for q in range(n))
            for j, v in enumerate(cols):
                factor = n // 2 * ((j == 0) + s * (j == i))
                assert [
                    sum(x * y for x, y in zip(row, v, strict=True)) for row in a
                ] == [factor * x for x in v]


def layout(b, low):
    blocks = {0: (0, 4**low)}
    end = 4**low
    for ell in range(1, b + 1):
        size = 4 ** (low + ell)
        assert end <= size
        blocks[ell] = (size, size)
        end = 2 * size
    return blocks, end


def code(x, b, signs):
    return signs[0] + sum(
        (1 << (i + 1)) * signs[i + 1] * (2 * bit(x, i) - 1) for i in range(b)
    )


def capacity(h):
    s = binary_exponent(h)
    b = (h - 1).bit_length()
    t = b
    low = max(1, 9 - s)
    space = 2 * (low + b) + 1 + t
    assert space - t >= 16
    k = s + space + 2
    assert k == s + 3 * b + 2 * low + 3
    assert low >= 1 and (h // 2 * (1 << low)) % 256 == 0
    blocks, used = layout(b, low)
    assert used == 2 ** (space - t)
    assert all(size % 4**low == 0 for _, size in blocks.values())
    return k, b, low


def all_signs(h):
    k, b, low = capacity(h)
    for signs in product((-1, 1), repeat=b + 1):
        amps = [abs(code(j - 1, b, signs)) for j in range(1, h)]
        assert len(set(amps)) == h - 1 and all(x % 2 for x in amps)
        assert all((x * h // 2 * 2**low) % 256 == 0 for x in amps)
    return k


def walsh(v):
    out = v[:]
    m = 1
    while m < len(out):
        for start in range(0, len(out), 2 * m):
            for i in range(start, start + m):
                out[i], out[i + m] = out[i] + out[i + m], out[i] - out[i + m]
        m *= 2
    return out


def direct():
    """All frequencies and all added edges at h = 4 with reduced scale L = 1."""
    h, b, low = 4, 2, 1
    blocks, used = layout(b, low)
    width = (used - 1).bit_length()
    n = 1 << (width + b)
    indicator = [0] * n
    other = []
    for j in range(1, h):
        mask = [0] * n
        address = j << width
        for ell, (start, length) in blocks.items():
            direction = 1 if not ell or bit(j - 1, ell - 1) else -1
            for x in range(length):
                pos = address + start + x
                assert not indicator[pos] and (pos >> width) == j
                indicator[pos] = 1
                mask[pos] = direction * prod(
                    sign(bit(x, 2 * i) * bit(x, 2 * i + 1)) for i in range(low + ell)
                )
        other.append(walsh(mask))
    plain = walsh(indicator)
    for u in range(n):
        assert plain[u] % 4**low == 0
        signs = []
        for ell in range(b + 1):
            start = blocks[ell][0]
            signs.append(
                sign(
                    (u & start).bit_count()
                    + sum(bit(u, 2 * i) * bit(u, 2 * i + 1) for i in range(low + ell))
                )
            )
        for j, v in enumerate(other, 1):
            address_sign = sign(((u >> width) & j).bit_count())
            assert v[u] == address_sign * 2**low * code(j - 1, b, signs)
        assert len({plain[u], *(v[u] for v in other)}) == h
    return n


def first_k(h):
    return capacity(h)[0]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    matrix = paley12()
    check_matrices(matrix)
    check_matrices(doubled(matrix))
    print("Hadamard orders 12 and 24. Both edge matrices checked on every column.")
    for h in (4, 8, 12, 16, 20, 24, 32, 48, 64):
        all_signs(h)
    assert (first_k(12), first_k(24)) == (31, 33)
    assert (first_k(2), first_k(4)) == (23, 25)
    flexible = {0, 1, 2, 4, 5, 8, 10}
    costs = [
        min(
            2 * (int(a != 0) + int(b != 0))
            for a in flexible
            for b in flexible
            if a + b == i
        )
        for i in range(16)
    ]
    for d in range(3, 65536, 2):
        g = d.bit_length()
        m = d // 2
        binary = 2 * m.bit_count() - (m % 2)
        short = (m & 1) + (m & 2)
        rest = m >> 2
        while rest:
            short += costs[rest & 15]
            rest >>= 4
        p = min(binary, short)
        assert p + 1 <= min(2 * g - 2, g + 3)
        h = d << (p + 1)
        assert first_k(h) <= 7 * g + 17
    print(
        "All sign choices for nine sizes. Layout and exponent bounds checked for odd parts 3 to 65535."
    )
    print("Direct reduced-scale Walsh model verified on", direct(), "frequencies.")


if __name__ == "__main__":
    main()
