"""Exact cross-checks of the two cost comparisons in Theorem T."""

from itertools import product
from math import isqrt


def pair_cost(a, b):
    return 2 * (2 * a + 1) ** 2 + 16 * (2 * b + 1) ** 2


def pair_lower(k):
    return 8 * k * k + 10 * k + 16 * (k >= 3)


def integer_lower(ell):
    numerator = ell * (4 * ell * ell - 1)
    assert numerator % 3 == 0
    return numerator // 3


def triangle_check(limit):
    costs = []
    for t in range(limit + 1):
        offset = len(costs)
        layer = [pair_cost(t - 2 * b, b) for b in range(t // 2 + 1)]
        costs.extend(layer)
        assert len(costs) == (t // 2 + 1) * ((t + 1) // 2 + 1)
        assert 4 * len(costs) <= (t + 2) ** 2
        for j in range(offset + 1, len(costs) + 1):
            assert min(layer) >= 16 * j + 2 + 16 * (j == 3)
    total = 0
    for k, c in enumerate(sorted(costs), 1):
        total += c
        assert total >= pair_lower(k)
    assert sorted(costs)[:4] == [18, 34, 66, 114]
    print(f"Triangle through level {limit}. Checked {len(costs)} possible pairs.")


def charge_check(limit):
    # The quadratic polynomial is X^2 - trace*X + determinant.
    count = 0
    for trace, determinant in product(range(-limit, limit + 1), repeat=2):
        delta = trace**2 - 4 * determinant
        if delta <= 0 or isqrt(delta) ** 2 == delta:
            continue
        value = 4 * (trace**2 - 2 * determinant) + 4 * trace + 2
        assert value == 2 * (trace + 1) ** 2 + 2 * delta >= 4
        count += 1
    print(f"Conjugate charge checked on {count} real irreducible quadratics.")


def margin_check(limit):
    for exceptional in [False, True]:
        best = None
        cases = 0
        for k, ell in product(range(limit + 1), repeat=2):
            n = 2 * k + ell + 3 + exceptional
            if n < 11 or (exceptional and k >= 2 and n < 13):
                continue
            bound = pair_lower(k) + integer_lower(ell) + 4 * exceptional
            gap = bound - n * (n - 1)
            rem = 48 * (k >= 3) + 4 * ell**3 - 6 * ell**2
            if exceptional:
                rem += 3 * (2 * k - ell - 1) ** 2 - 28 * ell - 27
            else:
                rem += 3 * (2 * k - ell) ** 2 - 16 * ell - 18
            assert 3 * gap == rem and gap > 0
            entry = (gap, n, k, ell)
            best = entry if best is None else min(best, entry)
            cases += 1
        print(f"Exceptional {exceptional}. {cases} bounds. Least (gap, N, k, ell) {best}")
        if exceptional:
            assert best == (1, 13, 3, 3)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run these checks.")
    triangle_check(128)
    charge_check(256)
    margin_check(512)
    print("All three-state inequalities passed.")


if __name__ == "__main__":
    main()
