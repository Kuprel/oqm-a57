"""Construct Hadamard matrices by disjoint complementary sequences.

The test checks every row pair up to simultaneous cyclic translation.
A row is stored as an integer with one bit per column. Equal numbers
of agreements and disagreements mean the real dot product is zero.
"""


def sign(v):
    return -1 if v % 2 else 1


def golay(t):
    if t == 1:
        return [1], [1]
    if t == 10:
        a = [1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
        b = [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
        return a, b
    assert t % 2 == 0
    a, b = golay(t // 2)
    return a + b, a + [-x for x in b]


def intervals(m):
    pieces = [0, 1, 2, 4, 5, 8, 10]
    blocks = [[1]] if m % 2 else []
    if m & 2:
        blocks.extend(golay(1))
    rest, scale = m // 4, 2
    while rest:
        a, b = min(
            ((a, b) for a in pieces for b in pieces if a + b == rest % 16),
            key=lambda pair: sum(x != 0 for x in pair),
        )
        for k in (a, b):
            if k:
                blocks.extend(golay(k * scale))
        scale *= 16
        rest //= 16
    assert sum(map(len, blocks)) == m
    return blocks


def labels(d, blocks):
    """Select the contributing sign and matrix at each cyclic difference."""
    positive = [(1, i, a) for i, block in enumerate(blocks) for a in block]
    negative = [(-1, i, a) for _, i, a in reversed(positive)]
    assert 2 * len(positive) + 1 == d
    return [(0, 0, 1), *positive, *negative]


def entry(label, x, y, u, t):
    """Entry of a block, indexed by row (x,y) and column (u,t)."""
    side, i, a = label
    if not side:
        return sign((x & u).bit_count() + y * (t + x.bit_count()))
    # Earlier bits flip. Only the parity compatible with y+t survives.
    z = (x ^ ((1 << i) - 1)) & ~(1 << i)
    b = (t + y + z.bit_count()) & 1
    z |= b << i
    local = sign(b) if side == 1 else -sign((x >> i) & 1)
    return a * sign((z & u).bit_count()) * local


def check(d):
    blocks = intervals(d // 2)
    p = len(blocks)
    n = 1 << p
    size = d * 2 * n
    parts = labels(d, blocks)
    g = (d - 1).bit_length()
    assert p + 1 <= max(1, min(2 * g - 2, g + 3))
    rows = [
        sum(
            (entry(label, x, y, u, t) == 1) << (q * 2 * n + 2 * u + t)
            for q, label in enumerate(parts)
            for u in range(n)
            for t in range(2)
        )
        for x in range(n)
        for y in range(2)
    ]
    mask = (1 << size) - 1
    for k in range(0, size, 2 * n):
        for j, v in enumerate(rows):
            rotated = (v >> k) | ((v << (size - k)) & mask)
            for i, r in enumerate(rows):
                distance = (r ^ rotated).bit_count()
                assert distance == (0 if i == j and k == 0 else size // 2)
    return size


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    sizes = [check(d) for d in range(1, 32, 2)]
    sizes.extend(check(d) for d in (41, 43, 81, 121, 161, 321))
    print("Every cyclic row comparison passed. Hadamard orders", sizes)
