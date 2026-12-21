"""Independent arithmetic checks for Theorem R, with Python 3.11 or newer.

Compute the transforms from the individual signed regions, including
their unsigned supports. Recover the frequency from either an integer
root or the coefficients of the irreducible quadratic. The unbounded
proof, independent of these tests, is in Witness/Regular.lean.
"""

from dataclasses import dataclass
from math import isqrt
from random import Random


def mask(n):
    return (1 << n) - 1


def low(w, n):
    return w & mask(n)


def high(w, bits, n):
    return w >> (bits - n)


def sign(w):
    return 1 - 2 * (w.bit_count() & 1)


def valuation(w):
    if not w:
        raise ValueError("valuation at zero")
    return (w & -w).bit_length() - 1


def epsilon(x, d):
    return sign(x & (x >> 1) & (mask(2 * d) // 3))


def bent(x, d):
    """Walsh transform of the paired quadratic sign on 2d bits."""
    return (1 << d) * epsilon(x, d)


def flat(x, n):
    return (1 << n) if x == 0 else 0


def digit(a, b):
    """Signed sum encoding the first argument."""
    value = 0
    original = a
    while a:
        p = a & -a
        value += p * sign(original & b & (2 * p - 1))
        a -= p
    return value


def digits(a, b, r):
    """Invert two signed sums in tandem."""
    x = y = 0
    for i in range(r):
        x |= (a & 1) << i
        y |= (b & 1) << i
        s = sign(x & y)
        a = (a - s * (a & 1)) // 2
        b = (b - s * (b & 1)) // 2
    assert a == b == 0
    return x, y


def recover_prefix(alpha, v, n):
    beta = 0
    for i in range(n):
        beta |= (v & 1) << i
        v = (v - sign(alpha & beta) * (v & 1)) // 2
    return beta


def odd_sqrt(square, bits):
    """The unique positive magnitude below 2^(bits-2), by lifting."""
    a = 1
    for i in range(3, bits):
        if (square - a * a) >> i & 1:
            a += 1 << (i - 1)
    assert (a * a - square) % (1 << bits) == 0
    return min(a, (1 << (bits - 1)) - a)


def signed_odd(magnitude, residue):
    assert magnitude & 1 and residue & 1
    return magnitude if (magnitude - residue) % 4 == 0 else -magnitude


def signs_code(w, n, expected):
    """Read n successive signs relative to known factors."""
    result = 0
    for i in range(n):
        target = expected(i, result)
        term = (w >> i) - (2 if i + 1 < n else 0)
        assert term & 1
        actual = 1 if term % 4 == 1 else -1
        result |= int(actual != target) << i
        w -= actual << i
    assert not low(w, n + 1)
    return result


@dataclass(frozen=True)
class Family:
    r: int
    c: int

    def __post_init__(self):
        assert self.r >= 23 and self.c in (2, 3)

    @property
    def exponent(self):
        return 2 * self.r + 3 + self.c

    @property
    def q(self):
        return self.c + 2

    def address(self, j, i):
        """Header, fixed low bits and free high bits. Label -1 means star."""
        a = self.r - j
        k = (a + 6) // 2 + (-1 if i == -1 else i + 1)
        free = 2 * k - a
        if i == 5:
            p, tag = 7, j - 1
        else:
            p = 3 if i <= 2 else 3 ^ (1 << (i - 3))
            tag = ((j - 1) << 2) + (i + 1 if i <= 2 else i - 3)
        assert 3 <= free <= 18 and tag < 1 << (self.r - free)
        return p, tag, free

    def pulse(self, i):
        p, t = (1 << i, 0) if i < self.c else (1, 1 << (i - self.c))
        return p, t, 2 if p == 2 else 3, 2 * (i + 2)

    def verify_tags(self):
        """Check every spatial cylinder by exact prefix comparison."""
        cells = []

        def push(p, t, z, free):
            assert 0 <= p < (1 << self.c) and 0 <= z < (1 << (self.r - free))
            for old, u, prefix, k in cells:
                if old == p and (t == u or u is None or t is None):
                    assert low(z ^ prefix, self.r - max(free, k))
            cells.append((p, t, z, free))

        push(0, None, 0, self.r)
        for i in range(self.q):
            push(*self.pulse(i))
        push(1, None, 0, 0)
        for j in range(1, self.r + 1):
            push(2 if j == 1 else 1, None, 1 << (j - 1), self.r - j)
            for i in range(-1, self.q + 1):
                p, z, free = self.address(j, i)
                push(p, None, z, free)
        return len(cells)

    def transforms(self, alpha, beta, nu, pi):
        """Sum the trace, D, K and unsigned supports over spatial regions."""
        r = self.r
        full = flat(alpha | beta | nu | pi, 2 * r + self.q)
        total = full - flat(nu, 2) * (1 << r) * sign(alpha & beta)
        total += 4 * digit(beta, alpha)
        for i in range(self.q):
            p, t, tag, free = self.pulse(i)
            phase = sign(pi & p) * sign(nu & t) * sign(beta & tag)
            z = high(beta, r, free)
            total += phase * flat(alpha, r) * (flat(z, free) - bent(z, free // 2))

        same = other = support = 0
        cylinder = flat(alpha | nu, r + 2)
        for j in range(1, r + 1):
            unit = 1 << (j - 1)
            prefix_sum = (1 << j) if low(alpha, j) == unit else 0
            if not (cylinder or prefix_sum):
                continue
            a = r - j
            x, z = alpha >> j, beta >> j
            phase = sign(pi & (2 if j == 1 else 1)) * sign(beta & unit)
            support += phase * cylinder * flat(z, a)
            factor = bent(nu, 1)
            if a:
                raw = (1 << a) * sign(x & z) - 4 * digit(x, z)
                factor = factor * (raw - 1) + flat(nu, 2)
            same += phase * prefix_sum * factor
            if j == r:
                support += sign(pi & 1) * cylinder
                same += sign(pi & 1) * prefix_sum * flat(nu, 2)
            for i in range(-1, self.q + 1):
                p, tag, free = self.address(j, i)
                phase = sign(pi & p) * sign(beta & tag)
                z = high(beta, r, free)
                support += phase * cylinder * flat(z, free)
                pair = bent(x + (z << a), (a + free) // 2)
                aux = flat(nu, 2) if i == -1 else bent(nu, 1)
                if 1 <= i <= 2:
                    aux *= sign(nu & (1 << (i - 1)))
                other += phase * prefix_sum * pair * aux
        assert not support % (1 << (r + 5))
        total += support
        diff = same + other
        cross = support - same + other
        assert (total - diff) % 2 == (total + diff) % 2 == cross % 2 == 0
        return (total - diff) // 2, (total + diff) // 2, cross // 2

    def spectral(self, *frequency):
        left, right, cross = self.transforms(*frequency)
        trace = left + right
        determinant = left * right - cross**2
        if not any(frequency):
            assert left == right and cross > 0
        delta = trace**2 - 4 * determinant
        root = isqrt(delta)
        if root**2 == delta:
            assert frequency[0] == 0
            return [(trace - root) // 2, (trace + root) // 2]
        assert valuation(delta) % 2 == 1
        return trace, determinant

    def decode(self, data):
        """Only a single integer eigenvalue or a monic quadratic is supplied."""
        r = self.r
        trace = data[0] if isinstance(data, tuple) else 2 * data
        assert not trace % 4
        if not isinstance(data, tuple):
            beta = low(trace // 4, r)
            tail = trace >> (r + 2)
            test = 1 - (tail & 1)
            tail += test
            pi = nu = 0
            for i in range(self.c if test else self.q):
                p, _, tag, free = self.pulse(i)
                z = high(beta, r, free)
                phase = sign(beta & tag) * sign(pi & p)
                odd = phase * ((flat(z, free) - bent(z, free // 2)) >> (i + 2))
                assert odd & 1
                bit = int((tail - odd - 2 * (i + 1 < self.q)) % 4 != 0)
                if i < self.c:
                    pi |= bit << i
                else:
                    nu |= bit << (i - self.c)
                tail = (tail - (-1) ** bit * odd) // 2
            assert (nu == 0) == test
            return 0, beta, nu, pi

        delta = trace**2 - 4 * data[1]
        exp = valuation(delta)
        reduced = delta >> exp
        j = (exp - 1) // 2 - 1
        assert 1 <= j <= r
        a = r - j
        b = (a + 6) // 2
        x_abs = odd_sqrt(reduced, 2 * b)
        y_abs = isqrt((reduced - x_abs**2) >> (2 * b))
        assert reduced == x_abs**2 + (y_abs << b) ** 2
        test = y_abs & 1
        chi = (1 if trace >= 0 else -1) * (-1 if test else 1)
        v = trace // 4 + (test * chi << r)
        alpha = 1 << (j - 1)
        beta = recover_prefix(alpha, v, j)
        earlier = sign(alpha & beta)
        if a:
            x = signed_odd(x_abs, (1 << a) - 1 + 2 * test)
            p = ((1 << a) * chi * earlier - 1 + 2 * test - x) // 4
            second = ((v - digit(beta, alpha)) * earlier) >> j
            ax, bz = digits(p, second, a)
            alpha |= ax << j
            beta |= bz << j
        else:
            assert x_abs == abs(1 + 2 * test * earlier)

        def eta(i):
            _, tag, free = self.address(j, i)
            pair = (alpha >> j) + (high(beta, r, free) << a)
            return sign(beta & tag) * epsilon(pair, (a + free) // 2)

        if test:
            y = (signed_odd(y_abs, eta(-1) + 2) - eta(-1)) // 2
        else:
            y = signed_odd(y_abs // 2, eta(0) + 2)
        q = signs_code((y - eta(0)) // 2, self.q, lambda i, _: eta(i + 1))
        assert (low(q, 2) == 0) == test
        return alpha, beta, low(q, 2), q >> 2


def transform(values):
    out = list(values)
    gap = 1
    while gap < len(out):
        for i in range(len(out)):
            if not i & gap:
                out[i], out[i + gap] = out[i] + out[i + gap], out[i] - out[i + gap]
        gap *= 2
    return out


def local_checks():
    for length in range(1, 9):
        n = 1 << length
        base, u, v = [], [], []
        for z in range(n):
            for x in range(n):
                top = (x | z).bit_length()
                s = sign(x & z)
                base.append(s)
                u.append(s if z.bit_length() == top and top else 0)
                v.append(s if x.bit_length() == top and top else 0)
        tr, tu, tv = map(transform, (base, u, v))
        for i in range(n * n):
            a, b = i % n, i // n
            assert tr[i] == n * sign(a & b)
            assert tu[i] == 2 * digit(a, b) and tv[i] == 2 * digit(b, a)
            assert digits(tu[i] // 2, tv[i] // 2, length) == (a, b)
            assert (1 if tv[i] >= 0 else -1) == sign(a & b)
        raw = []
        for t in range(4):
            raw.extend(
                1 if i == 0 else epsilon(t, 1) * (s - 2 * u[i])
                for i, s in enumerate(base)
            )
        for i, w in enumerate(transform(raw)):
            f, t = i % (n * n), i // (n * n)
            assert w == bent(t, 1) * (tr[f] - 2 * tu[f] - 1) + 4 * (t == 0)
            assert abs(w // 2) < 4 * n and (w // 2) & 1
        assert transform(epsilon(x, length) for x in range(n * n)) == [
            bent(x, length) for x in range(n * n)
        ]
    for shift in [0, 1, 2]:
        values = transform(epsilon(x ^ shift, 1) for x in range(4))
        assert values == [bent(w, 1) * sign(w & shift) for w in range(4)]
    for d in range(2, 7):
        values = transform(1 - epsilon(x, d) for x in range(1 << (2 * d)))
        for z, value in enumerate(values):
            assert value == flat(z, 2 * d) - bent(z, d)
            assert valuation(value) == d
    for bits in range(3, 17):
        for w in range(1, 1 << (bits - 2), 2):
            assert odd_sqrt(w * w, bits) == w
    print(
        "Direct Walsh sums, signed digits, shifted signs, trace pulses and odd square lifts passed."
    )


def probes(g):
    rng = Random(19710603 + g.exponent)
    r = g.r
    for beta in [0, 1, mask(r), rng.getrandbits(r)] + [1 << j for j in range(r)]:
        for q in range(1 << g.q):
            yield 0, beta, q & 3, q >> 2
    for j in range(1, r + 1):
        for q in range(1 << g.q):
            for alpha, beta in [
                (1 << (j - 1), 0),
                (mask(r) ^ mask(j - 1), mask(r)),
                ((1 + 2 * rng.getrandbits(r - j)) << (j - 1), rng.getrandbits(r)),
            ]:
                yield alpha, beta, q & 3, q >> 2
    for _ in range(512):
        yield tuple(rng.getrandbits(n) for n in (r, r, 2, g.c))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled.")
    local_checks()
    for g in [Family(23, 2), Family(23, 3), Family(47, 2), Family(91, 3)]:
        cells = g.verify_tags()
        integers = doubles = quadratics = 0
        seen = {}
        for frequency in dict.fromkeys(probes(g)):
            info = g.spectral(*frequency)
            if isinstance(info, list):
                integers += 1
                doubles += info[0] == info[1]
                if frequency[2]:
                    assert info[0] == info[1]
                values = set(info)
            else:
                quadratics += 1
                values = {info}
            for value in values:
                assert g.decode(value) == frequency
                assert value not in seen
                seen[value] = frequency
        assert 0 < doubles < integers
        print(
            f"Order 2^{g.exponent}, {cells} disjoint cylinders. "
            f"Tested {integers} integer blocks ({doubles} scalar), "
            f"{quadratics} irreducible quadratics."
        )
    print(
        "All sampled frequencies recovered. Lean proves separation at every frequency."
    )


if __name__ == "__main__":
    main()
