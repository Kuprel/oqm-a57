"""Exact Delaunay cells and the construction by perpendicular vectors.

These routines take a positive definite integral Gram matrix and a linear
form. They have no access to graph entries, eigenvectors or edge coordinates.
"""
from collections import defaultdict
from fractions import Fraction
from math import isqrt, lcm

from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form


def dual(generators):
    """Columns generate a rational lattice. Return a basis for its Euclidean dual."""
    d = generators.rows
    if not d:
        return zeros(0, 0)
    den = lcm(*(int(x.q) for x in generators))
    h = hermite_normal_form(Matrix((generators * den).tolist()))
    if h.cols != d:
        raise ValueError("The given generators do not span.")
    return den*h.T.inv()


def fractional(a):
    return Fraction(int(a.p), int(a.q))


def ball(gram, linear, bound):
    """All z in Z^d satisfying z' G z - l' z <= bound. Rational LDL recursion."""
    d = gram.rows
    if not d:
        if bound >= 0:
            yield ()
        return
    c = gram.inv()*linear/2
    radius = fractional((c.T*gram*c)[0]+bound)
    low, diag = gram.LDLdecomposition(hermitian=False)
    center = [fractional(x) for x in c]
    weight = [fractional(x) for x in diag.diagonal()]
    assert min(weight) > 0
    coefs = [[(j, fractional(low[j, i])) for j in range(i+1, d) if low[j, i]] for i in range(d)]
    word = [0]*d

    def visit(i, room):
        if i < 0:
            yield tuple(word)
            return
        shift = center[i] - sum(a*(word[j]-center[j]) for j, a in coefs[i])
        m, n = shift.numerator, shift.denominator
        margin = isqrt(int(room*n*n / weight[i]))
        for x in range(-((margin-m)//n), (margin+m)//n+1):
            word[i] = x
            yield from visit(i-1, room - weight[i]*(x-shift)**2)

    if radius >= 0:
        yield from visit(d-1, radius)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def neg(a):
    return tuple(-x for x in a)


class Cell:
    def __init__(self, gram, linear):
        d = self.d = gram.rows
        if (gram.shape != (d, d) or gram != gram.T or linear.shape != (d, 1)
                or not all(v.is_Integer for v in (*gram, *linear))):
            raise ValueError("Expected integral Gram data.")
        self.gram = gram
        self.linear = linear
        self.rows = tuple(tuple(map(int, row)) for row in gram.tolist())
        self.h = tuple(map(int, linear))
        self.zero = (0,)*d

    def pair(self, a, b):
        return dot(a, (dot(row, b) for row in self.rows))

    def nearest(self):
        points = set(ball(self.gram, self.linear, 0))
        assert self.zero in points
        assert all(self.pair(x, x) == dot(x, self.h) for x in points)
        return points

    def atoms_by_shortest(self, bound):
        """Inspect shortest vectors in residue classes before orienting them."""
        classes = defaultdict(list)
        norms = {}
        for x in ball(self.gram, zeros(self.d, 1), bound):
            v = tuple(z % 2 for z in x)
            n = self.pair(x, x)
            if n < norms.get(v, bound+1):
                norms[v] = n
                classes[v] = [x]
            elif n == norms[v]:
                classes[v].append(x)
        atoms = set()
        for v, xs in classes.items():
            if len(xs) != 2:
                continue
            x, y = xs
            assert neg(x) == y
            if dot(x, self.h) < 0:
                x = y
            if dot(x, self.h) == norms[v]:
                atoms.add(x)
        return atoms

    def atoms_by_cell(self, points):
        """A faster alternative when the dimension is larger."""
        pos = points - {self.zero}
        return {x for x in pos if not any(add(x, neg(y)) in pos for y in pos)}

    def assemble(self, atoms):
        """Count representations and coalesce cliques with the same sum."""
        sums = {self.zero: 1}
        for x in sorted(atoms):
            y = tuple(dot(row, x) for row in self.rows)
            for a, count in tuple(sums.items()):
                pairing = dot(y, a)
                assert pairing >= 0
                if pairing == 0:
                    b = add(x, a)
                    sums[b] = sums.get(b, 0) + count
        return sums
