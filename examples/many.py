"""Independent arithmetic checks for Theorem M, using only Python integers.

The small tests exhaust matrices and Walsh frequencies at reduced sizes.
The large test uses valid size bounds but samples label strings. The proof
for every label is in Witness/Exponents.lean and its imports.
"""

from itertools import product
from math import prod
from random import Random

from hadamard import doubled, paley12
from joint import bent, portion, signals
from large import walsh


def labels(sizes):
    return product(*(range(s) for s in sizes))


def cut(i, area):
    return tuple(i[k] for k in area)


def apply_block(h, full, matrix, eigen):
    """Test action on every column by direct summation."""
    for x, row in enumerate(matrix):
        assert all(v == matrix[y][x] and v in (0, 1) for y, v in enumerate(row))
        for i, k in enumerate(full):
            total = sum(v * h[y][i] for y, v in enumerate(row))
            assert total == h[x][i] * eigen[k]


def check_matrices():
    # The Paley factor need not be symmetric. Give it nonconsecutive partners.
    h2 = doubled([[1]])
    mats = [h2, paley12(), h2]
    sizes = list(map(len, mats))
    full = list(labels(sizes))
    h = [[prod(mats[j][x[j]][i[j]] for j in range(3)) for i in full] for x in full]
    d, zero = (1, 0, 0), (0, 0, 0)
    h_total = len(full)
    checks = 0
    for area in [(0, 2), (0, 1)]:
        p = prod(cut(sizes, area))
        outside = tuple(k for k in range(3) if k not in area)

        def atom(key, x, y, area=area, outside=outside):
            if cut(x, outside) != cut(y, outside):
                return 0
            return prod(
                mats[j][x[j]][a] * mats[j][y[j]][a]
                for j, a in zip(area, key, strict=True)
            )

        for key in labels(cut(sizes, area)):
            if not key[-1]:
                continue
            for sign in [-1, 1]:
                crosses, tiles = [], []
                for x in full:
                    a, b = [], []
                    for y in full:
                        selected = atom(key, x, y)
                        origin = atom(cut(d, area), x, y)
                        mirror = 2 * (x == y) - mats[0][x[0]][1] * mats[0][y[0]][1]
                        value = mirror - selected + origin
                        assert abs(value) == 1
                        a.append((1 + sign * value) // 2)
                        b.append((abs(selected) + sign * selected) // 2)
                    crosses.append(a)
                    tiles.append(b)
                cross, tile = {}, {}
                for i in full:
                    eq = cut(i, area) == key
                    at_pivot = cut(i, area) == cut(d, area)
                    inside = cut(i, area) == cut(zero, area)
                    signed = 2 - h_total * (d == i) - p * (eq - at_pivot)
                    cross[i] = (h_total * (i == zero) + sign * signed) // 2
                    tile[i] = p // 2 * (inside + sign * eq)
                assert cross[zero] == h_total // 2 + sign
                apply_block(h, full, crosses, cross)
                apply_block(h, full, tiles, tile)
                checks += 2
    print(
        f"Tensor basis of order {h_total}, checked all columns of {checks} binary matrices."
    )


def amplitude(word, q):
    v = 1
    for k in range(word.bit_length()):
        size = 4 ** (k + 2)
        v += (
            ((word >> k) & 1)
            * 2 ** (k + 2)
            * (1 - 2 * (q // size & 1))
            * bent(q % size)
        )
    return v


def check_slices():
    # Two nested levels. All tickets, including inactive ones, have addresses.
    sizes, bits, addr = [2, 2, 4], 2, 5
    width = 2 * (bits + 2)
    s, t = signals(addr + width)
    tag, active = 0, 0
    for j in [1, 2]:
        spectra = []
        for c in labels(sizes[: j + 1]):
            tag += 1
            assert tag < 2**addr
            if not c[-1]:
                continue
            word = [1, 0][c[-1]] if j == 1 else [2, 0, 3, 1][c[-1]]
            active += 1
            points = list(portion(word))
            for f in [s, t]:
                values = [0] * len(f)
                for z in points:
                    k = (z << addr) | tag
                    values[k] = f[k]
                    assert f[k] == f[tag] * bent(z)
                spectrum = walsh(values)
                for q, v in enumerate(spectrum):
                    assert v % 2 == 1 and abs(v) <= 4 * sizes[j]
                    assert abs(v) == abs(amplitude(word, q >> addr))
                if f is s:
                    spectra.append(spectrum)
            # The two extra bits carry one full bent pair.
            a = [0] * 2 ** (width + 2)
            for z in points:
                for pair in range(4):
                    a[(pair << width) | z] = bent(pair) * bent(z)
            e, abs_e = walsh(a), walsh(list(map(abs, a)))
            for q, v in enumerate(e):
                assert abs_e[q] % 4 == 0
                assert v == 2 * bent(q >> width) * amplitude(word, q % (1 << width))
        for column in zip(*spectra, strict=True):
            assert sum(column) % 2 == 0
    print(
        f"Checked {tag} addresses, {active} active, all {len(s)} frequencies of both signals."
    )


def recover_word(value, q, b):
    """Recover low bits from a signed sum known only up to an overall sign."""
    assert value % 2 == 1
    v = value if value % 4 == 1 else -value
    v = (v - 1) // 4
    word = 0
    for k in range(b):
        bit = v % 2
        size = 4 ** (k + 2)
        sign = (1 - 2 * (q // size & 1)) * bent(q % size)
        word |= bit << k
        v = (v - bit * sign) // 2
    assert not v
    return word


def check_routes():
    # Each successive order is at least 16 times the preceding power bound.
    # Exercise both signs and arbitrary even pivot contributions.
    rng = Random(57)
    count = 0
    for b in [10, 29, 45]:
        for length in [3, 6, 12]:
            bits = [b + 5 * j for j in range(length)]
            sizes = [(2 ** (k - 1) + 256) for k in bits]
            spare = 1 << (bits[-1] + 5)
            for _ in range(256):
                digits = [rng.randrange(h) if rng.randrange(3) else 0 for h in sizes]
                q = rng.randrange(1 << (2 * bits[-1] + 4))
                values = []
                for x, k in zip(digits, bits, strict=True):
                    if x:
                        v = amplitude(x, q) * rng.choice([-1, 1])
                        assert abs(v) <= 4 * (1 << k)
                    else:
                        v = 2 * rng.randint(-(2 ** (k + b)), 2 ** (k + b))
                    values.append(v)
                total, current = 0, 1
                for h, v in zip(sizes, values, strict=True):
                    current *= h
                    total += current * v
                total += current * spare * rng.randint(-4321, 4321)
                recovered = []
                for j, (h, k) in enumerate(zip(sizes, bits, strict=True)):
                    next_h = sizes[j + 1] if j + 1 < length else spare
                    assert total % h == 0 and next_h > 8 * 2**k
                    total //= h
                    v = (total + next_h // 2) % next_h - next_h // 2
                    x = recover_word(v, q, k) if v % 2 else 0
                    recovered.append(x)
                    if x:
                        assert v == values[j]
                    # Earlier digits and frequency fix this contribution in the proof.
                    total -= values[j]
                assert digits == recovered and total % spare == 0
                count += 1
    print(
        f"Recovered {count} sampled strings of up to 12 coordinates, including even corrections."
    )


def check_cutoffs():
    for r in [12, 13, 20, 37, 81]:
        u0 = max(64 * r * (4 * r + 1), 8 * 2 ** (256 * r) + 14)
        budget = (6 * r + 11) * (32 * r + 2)
        yield_bits = (32 * r - 1) * (4 * r)
        assert (2 * r - 6) * (budget + 1) <= 3 * r * yield_bits
        for u in [u0, u0 + 1, 3 * u0]:
            g = 32 * r * u
            b = g + 2 * u
            m = (2 * r + 11) * b
            assert 4 * (g // (256 * r + 2)) + 4 * 2 ** (256 * r) + 7 <= u
            assert g + u + 5 * (2 * r - 1) <= b
            assert m // 2 + 4 <= (r + 8) * g
            assert (2 * r + 8) * b + (2 * r).bit_length() <= m - 2 * b - 4
            assert 2 * g * (4 * r + 1) <= u * u
            assert budget * u == 4 * r * b + m
            assert yield_bits * u == (g - u) * 4 * r
            for n in [budget * u + 6, budget * (u + 1) + 5]:
                assert (n - 6) // budget == u and n + 1 <= (budget + 1) * u
    print("Checked the finite and rounded bounds at 15 large parameter choices.")


if __name__ == "__main__":
    check_matrices()
    check_slices()
    check_routes()
    check_cutoffs()
