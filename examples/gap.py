"""Reproduce the arithmetic in Theorem G using traces and determinants.

The Lean proof covers every graph. This small independent calculation
checks all margins in the printed tables, without a graph census.
"""
from itertools import combinations_with_replacement
from math import isqrt


def weights(index):
    return (5, 3) if index == 1 else (1, 0)


def discount(index, rate, parity):
    base, extra = weights(index)
    integers = sum(
        max(0, rate - base * j**2, 2 * rate - 2 * (base + extra) * j**2)
        for j in range(1, isqrt(rate // base) + 1, 2)
    )

    # Derive a fresh bounding box, slightly larger than necessary.
    bound = isqrt(2 * rate // (base + extra)) + 2
    diagonals = [x for x in range(-bound, bound + 1) if x % 2 == parity]
    coupling_max = isqrt(2 * rate // (8 * base * index))
    costs = {}
    for x, y in combinations_with_replacement(diagonals, 2):
        for h in range(2, coupling_max + 1, 2):
            trace = x + y
            determinant = x * y - index * h**2
            disc = trace**2 - 4 * determinant
            if index < 3 and isqrt(disc) ** 2 == disc:
                continue
            price = (base + extra) * ((2 * x + 1) ** 2 + (2 * y + 1) ** 2)
            price += 8 * base * index * h**2
            if price >= 2 * rate:
                continue
            key = (trace, determinant) if index == 1 else (x, y, h)
            costs[key] = min(costs.get(key, price), price)

    return integers, sum(2 * rate - value for value in costs.values())


def check(equal, row):
    lo, hi, rate, integer, planes, endpoints = row
    indices = [1] if equal else [2, 3]
    for index, plane in zip(indices, planes, strict=True):
        for parity in (0, 1):
            actual = discount(index, rate, parity)
            if actual != (integer, plane):
                raise ValueError((index, rate, parity, actual))

    base, extra = weights(indices[0])
    margins = []
    for n in range(lo, hi + 1):
        reserve = 50 if equal else (16 if n == 6 else 0)
        # Twice the bound avoids half-integers between even endpoints.
        cap = 2 * base * n * (n - 1) + extra * n * (n - 2)
        lower = 2 * ((n - 2) * rate + reserve - integer - max(planes))
        margins.append(lower - cap)
    if min(margins) <= 0 or (margins[0], margins[-1]) != tuple(2 * m for m in endpoints):
        raise ValueError((row, margins))
    print(f"  {lo} to {hi}, rate {rate}, integer {integer}, planes {planes}, margins {endpoints}")


def main():
    print("Equal sizes")
    for row in [
        (8, 16, 160, 515, [80], (63, 159)),
        (16, 44, 400, 1995, [1904], (215, 719)),
        (44, 88, 900, 6710, [18408], (500, 2700)),
        (88, 120, 1320, 11945, [51200], (793, 25)),
    ]:
        check(True, row)
    print("Unequal sizes")
    for row in [
        (6, 6, 25, 80, [0, 0], (6, 6)),
        (8, 16, 25, 80, [0, 0], (14, 30)),
        (16, 48, 64, 344, [166, 72], (146, 178)),
        (48, 128, 169, 1456, [3536, 3312], (526, 46)),
    ]:
        check(False, row)
    print("Both parities, all three indices and all margins passed.")


if __name__ == "__main__":
    main()
