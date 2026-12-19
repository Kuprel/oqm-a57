"""Polynomial obstruction on the orthogonal sets of atoms.

Represent each surviving square-free monomial by its bit mask of atoms.
Multiplication coalesces repeated variables and kills nonorthogonal pairs.
No adjacency, graph, evaluation at a sum of atoms or binary word search
is used to compute the obstruction.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm


def accumulate(out, mask, coefficient):
    new = out.get(mask, 0)+coefficient
    if new:
        out[mask] = new
    elif mask in out:
        del out[mask]


class Polynomial:
    def __init__(self, cell, atoms):
        self.xs = sorted(atoms)
        self.bits = [1 << i for i in range(len(self.xs))]
        self.bad = {1 << i: sum(1 << j for j, y in enumerate(self.xs)
                                if i != j and cell.pair(x, y) != 0)
                    for i, x in enumerate(self.xs)}
        self.bad[0] = 0

    def exclude(self, x):
        if x not in self.bad:
            bit = x & -x
            self.bad[x] = self.bad[bit] | self.exclude(x-bit)
        return self.bad[x]

    def add_product(self, dest, a, b, sign=1):
        for x, v in a.items():
            bad = self.exclude(x)
            for y, w in b.items():
                if not bad & y:
                    accumulate(dest, x | y, sign*v*w)

    def multiply(self, a, b):
        out = {}
        self.add_product(out, a, b)
        return out

    def determinant(self, columns):
        """Exterior products. At step k the keys are k-element row sets."""
        minors = {0: {0: 1}}
        for vector in columns:
            next_minor = {}
            for m, v in minors.items():
                for i, x in enumerate(vector):
                    if m & (1 << i) or not x:
                        continue
                    target = next_minor.setdefault(m | (1 << i), {})
                    sign = -1 if (m >> i).bit_count() & 1 else 1
                    self.add_product(target, v, x, sign)
            minors = next_minor
        return minors.get((1 << len(columns))-1, {})

    def powers(self, matrices, one, slots):
        """Determinant of 1, x, ..., x^(d-1) in the product power basis."""
        selected = [i for s in slots for i in range(s.start, s.stop)]
        rows = [[{b: mat[i][j] for b, mat in zip(self.bits, matrices, strict=True) if mat[i][j]}
                 for j in selected] for i in selected]
        v = [{0: int(one[i])} if one[i] else {} for i in selected]
        powers = [v]
        for _ in range(len(selected)-1):
            result = []
            for row in rows:
                tmp = {}
                for x, y in zip(row, v, strict=True):
                    self.add_product(tmp, x, y)
                result.append(tmp)
            powers.append(result)
            v = result
        return self.determinant(powers)

    def scaled(self, family):
        actions = [family.action(a) for a in self.xs]
        scale = lcm(*(int(x.q) for mat in actions for x in mat))
        matrices = [[[int(x*scale) for x in row] for row in mat.tolist()] for mat in actions]
        return scale, matrices

    def cross(self, matrices, s, t):
        """det(M_s tensor I - I tensor M_t) in the reduced polynomial ring."""
        pairs = [(i, j) for i in range(s.start, s.stop) for j in range(t.start, t.stop)]
        cols = []
        for h, k in pairs:
            col = []
            for i, j in pairs:
                entry = {}
                if i == h or j == k:
                    for bit, m in zip(self.bits, matrices, strict=True):
                        a = (m[i][h] if j == k else 0) - (m[j][k] if i == h else 0)
                        if a:
                            entry[bit] = a
                col.append(entry)
            cols.append(col)
        return self.determinant(cols)

    def reduce(self, family):
        """Exact c(S) on page 2, including signs and both orders of each pair.

        Within a field the squared Vandermonde equals a trace determinant.
        Between distinct visible fields square a tensor difference determinant.
        Processing each unordered pair once avoids duplicate level factors.
        """
        k = family.algebra
        scale, matrices = self.scaled(family)
        poly = {0: 1}
        factor = 1
        for s in k.blocks:
            d = s.stop - s.start
            if d > 1:
                p = self.powers(matrices, k.one, [s])
                poly = self.multiply(poly, self.multiply(p, p))
                factor *= k.metric[s, s].det() * (-1)**(d*(d-1)//2)
                factor /= scale**(d*(d-1))
                if not poly:
                    return {}
        for i, j in family.pairs:
            s, t = k.blocks[i], k.blocks[j]
            m = (s.stop-s.start)*(t.stop-t.start)
            p = self.cross(matrices, s, t)
            poly = self.multiply(poly, self.multiply(p, p))
            if not poly:
                return {}
            factor *= Fraction((-1)**m, scale**(2*m))
        ans = {mask: int(v*factor) for mask, v in poly.items()}
        assert all(ans[mask] == v*factor for mask, v in poly.items())
        return ans

    def alternate(self, family):
        """One-and two-factor determinants detect all visible collisions.

        We use the square root of each trace discriminant up to a fixed
        nonzero scalar. Extra within-factor powers preserve nonvanishing.
        """
        _, matrices = self.scaled(family)
        checks = set()
        for group in family.visible:
            if len(group) > 1:
                checks.update(combinations(group, 2))
            else:
                checks.add(group)
        poly = {0: 1}
        for group in sorted(checks):
            cols = [family.algebra.blocks[i] for i in group]
            det = self.powers(matrices, family.algebra.one, cols)
            poly = self.multiply(poly, det)
            if not poly:
                return {}
        return poly

    def check(self, poly, cell, sums, valid, *, product=None):
        """Separate check by evaluation on every clique, after reduction."""
        from lattice import add
        seen = {}
        accepted = set()

        def visit(mask, point, later):
            seen[point] = seen.get(point, 0)+1
            value = sum(v for m, v in poly.items() if m & mask == m)
            if product is not None:
                assert value == product(point)
            if value:
                accepted.add(point)
            while later:
                bit = later & -later
                later -= bit
                if not self.exclude(mask) & bit:
                    visit(mask | bit, add(point, self.xs[bit.bit_length()-1]), later)

        visit(0, cell.zero, sum(self.bits))
        assert sums == seen and set(valid) == accepted and bool(accepted) == bool(poly)

