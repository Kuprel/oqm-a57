"""Check the simpler internal connection for large members of Theorem Q.

Only 15 linear coordinates are used. Every 8-bit parity vector is
checked with every 7-bit address. The independent reversal check uses
all possible eight consecutive pairs and odd residual inputs.
"""

from itertools import product


def sign(v):
    return 1 - 2 * (v & 1)


def bent(w):
    return sign((w & (w >> 1) & 0x5555).bit_count())


def walsh(f):
    out = f[:]
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for j in range(start, start + step):
                x, y = out[j], out[j + step]
                out[j] = x + y
                out[j + step] = x - y
        step *= 2
    return out


def addresses():
    edge = [0] * (1 << 15)
    edge[256] = 1
    for i in range(1, 7):
        for x in range(1 << (2 * (i + 1))):
            if bent(x) < 0:
                edge[(1 << (8 + i)) + x] = 1
    assert not edge[0]
    spectrum = walsh(edge)
    for k in range(256):
        seen = set()
        for address in range(128):
            x = spectrum[256 * address + k]
            assert x % 4 == (sign(address) + 2) % 4
            assert x % 256 not in seen
            seen.add(x % 256)
    print("Internal edges checked at all 32,768 parity and address choices.")


def forward(s, t, u, v, last):
    mul = 2 * sign(u * v)
    return mul * s - sign(u), mul * t - (-sign(u + v) if last else sign(v))


def undo(s, t, last, v_final):
    u = int(s % 4 == 3)
    v = (int(t % 4 == 3) ^ u ^ 1) if last else int(t % 4 == 3)
    if last:
        assert v == v_final
    mul = 2 * sign(u * v)
    return (s + sign(u)) // mul, (t + (-sign(u + v) if last else sign(v))) // mul, u, v


def test_decoder():
    # Starting with any two odd entries is equivalent modulo 2^10.
    lookup = {}
    for word in range(1 << 16):
        s, t, k = 1, 1, 0
        for i in range(8):
            u, v = word >> (2 * i) & 1, word >> (2 * i + 1) & 1
            s, t = forward(s, t, u, v, False)
            k |= (u ^ v) << i
        for a, b in product(range(2), repeat=2):
            x, y = forward(s, t, a, b, True)
            key = (b, *sorted((x * x % 2048, y * y % 2048)))
            assert lookup.setdefault(key, k) == k
            x, y, u, v = undo(x, y, True, b)
            assert (x, y, u, v) == (s, t, a, b)
            for i in reversed(range(8)):
                x, y, u, v = undo(x, y, False, b)
                assert u + 2 * v == word >> (2 * i) & 3
            assert (x, y) == (1, 1)
    print("Reversal and exchange checked for all 262,144 outer pair choices.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    addresses()
    test_decoder()
