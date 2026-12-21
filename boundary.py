# /// script
# requires-python = ">=3.11"
# dependencies = ["sympy==1.14.0"]
# ///
"""Reconstruct rank-two graphs from integer moments. See Boundary.tex.

Each of the 2n rows in a word has the six entries aa, ab, aj, bb, bj, jj
of a symmetric matrix. Nothing in the input specifies the other vertices.
All linear algebra is exact. The graph library is used only by the tests.
"""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, lcm

from sympy import QQ, Matrix, Poly, Rational, Symbol, zeros
from sympy.matrices.normalforms import hermite_normal_form

X = Symbol("x")


class Rejected(ValueError):
    """Necessary condition on a moment word failed."""


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def integral(matrix):
    return all(x.is_Integer for x in matrix)


def block(row):
    a, b, c, d, e, f = row
    return Matrix([[a, b, c], [b, d, e], [c, e, f]])


def triangle(matrix):
    return tuple(matrix[i, j] for i in range(3) for j in range(i, 3))


def lattice_basis(columns):
    den = lcm(*(int(x.q) for x in columns))
    return hermite_normal_form(Matrix((den * columns).tolist())) / den


def positive(matrix):
    """Symmetric Gaussian elimination by congruence."""
    while matrix.rows:
        if matrix[0, 0] <= 0:
            return False
        matrix = matrix[1:, 1:] - matrix[1:, :1] * matrix[:1, 1:] / matrix[0, 0]
    return True


def evaluate(poly, shift, start):
    out = zeros(*start.shape)
    for c in poly.all_coeffs():
        out = shift * out + c * start
    return out


def krylov(shift, a, d):
    cols = [a]
    for _ in range(d - 1):
        cols.append(shift * cols[-1])
    return Matrix.hstack(*cols)


def norm2(v, gram):
    return (v.T * gram * v)[0]


@dataclass
class System:
    gram: Matrix
    shift: Matrix
    ports: Matrix

    @property
    def n(self):
        return self.gram.rows

    def record(self):
        y = self.ports
        rows = []
        for _ in range(2 * self.n):
            rows.append(triangle(self.ports.T * self.gram * y))
            y = self.shift * y
        return tuple(rows)

    @property
    def index(self):
        return isqrt(int(self.gram.det(method="domain-ge")))


def reconstruct(word):
    """Realize the Hankel pair and change to a basis of the walk lattice."""
    n = len(word) // 2
    require(n >= 2 and len(word) == 2 * n, "length")
    require(
        all(
            len(row) == 6 and all(type(x) is int or getattr(x, "is_Integer", False) for x in row)
            for row in word
        ),
        "integer entries",
    )
    require(tuple(word[0]) == (1, 0, 1, 1, 1, n), "initial moment")
    require(all(0 <= x <= n ** (k + 2) for k, row in enumerate(word) for x in row), "moment bounds")
    h = list(map(block, word))

    def hankel(offset):
        return Matrix(3 * n, 3 * n, lambda i, j: h[i // 3 + j // 3 + offset][i % 3, j % 3])

    b, c = hankel(0), hankel(1)
    piv = b.rref()[1]
    require(len(piv) == n, "dimension")
    gram = b.extract(piv, piv)
    require(positive(gram), "positivity")
    inv = gram.inv()
    y = inv * b[list(piv), :]
    require(y.T * gram * y == b, "inconsistent Gram matrix")
    t = inv * c.extract(piv, piv)
    require(y.T * gram * t * y == c, "inconsistent shifted matrix")
    require(t.trace() == 0 and (t * t).trace() == h[1][2, 2], "trace identities")
    basis = lattice_basis(y)
    k = basis.inv()
    g, t, u = basis.T * gram * basis, k * t * basis, k * y[:, :3]
    require(integral(t) and integral(g) and integral(u), "walk lattice")
    det = int(g.det(method="domain-ge"))
    require(isqrt(det) ** 2 == det, "discriminant")
    return System(g, t, u)


def field_root(poly, coeffs):
    """One square root in Q[X]/poly, in increasing powers, or None."""
    d = poly.degree()
    if d == 1 or not any(coeffs[1:]):
        c = coeffs[0]
        if c >= 0:
            a, b = isqrt(int(c.p)), isqrt(int(c.q))
            if a * a == c.p and b * b == c.q:
                return Matrix([Rational(a, b), *([0] * (d - 1))])
        if d == 1:
            return None
    field = QQ.alg_field_from_poly(poly)
    z = field.zero
    for c in reversed(coeffs):
        z = z * field.unit + field.convert(c)
    (y,) = field.poly_ring("y").gens
    for f, _ in (y * y - z).factor_list()[1]:
        if f.degree() == 1:
            q = -f.get((0,), field.zero) / f[(1,)]
            values = [field.dom.to_sympy(u) for u in reversed(q.to_list())]
            return Matrix(values + [0] * (d - len(values)))
    return None


@dataclass
class Component:
    f: Poly
    tied: bool
    a: Matrix
    b: Matrix

    def contribution(self, t, shift):
        if t == 0:
            return self.a
        if t == 1:
            return self.b
        # Work in the simple summand with one of the marks as generator.
        assert not self.tied
        a, b = self.a, self.b
        if a.is_zero_matrix:
            a, b, t = b, a, 1 - t
        d = self.f.degree()
        powers = krylov(shift, a, d)
        beta = powers.gauss_jordan_solve(b)[0]
        # In this field b = beta a. Find a square root of 1-t+t beta^2.
        z = Poly.from_list(list(reversed(beta)), X, domain=QQ)
        sq = (z * z * t + (1 - t)).rem(self.f)
        coeffs = [sq.nth(i) for i in range(d)]
        root = field_root(self.f, coeffs)
        if root is None:
            return None
        v = powers * root
        assert (Poly.from_list(list(reversed(root)), X, domain=QQ) ** 2 - sq).rem(self.f).is_zero
        return v


def components(sys):
    """Orthogonal rational primary summands, including both lines at a tie."""
    g, t = sys.gram, sys.shift
    p = Poly(t.charpoly(X).as_expr(), X, domain=QQ)
    factors = p.factor_list()[1]
    squarefree = p.sqf_part()
    out = []
    common, different = False, False
    for f, m in factors:
        require(m <= 2, "multiplicity")
        r = squarefree.exquo(f)
        pair = evaluate(r * r.invert(f), t, sys.ports[:, :2])
        a, b = pair[:, 0], pair[:, 1]
        has_a, has_b = not a.is_zero_matrix, not b.is_zero_matrix
        require(has_a or has_b, "unseen summand")
        if m == 2:
            require(has_a and has_b, "missing mark at a double root")
            require(
                (a.T * g * krylov(t, b, f.degree())).is_zero_matrix,
                "nonorthogonal marks at a double root",
            )
            different = True
        else:
            common |= has_a and has_b
            different |= a != b and a != -b
        out.append(Component(f, m == 2, a, b))
    require(common, "no common simple slot")
    require(different, "constant squared profile")
    return out


def pool(sys):
    """The rational unit vectors that can occur in an integral extension.

    Use the return gcd to omit candidates excluded by shift integrality.
    This pruning is valid for every stable gluing simultaneously.
    """
    parts = components(sys)
    g, t, ports = sys.gram, sys.shift, sys.ports
    j = ports[:, 2]
    if any(c.tied for c in parts):
        den = 1
    else:
        den = gcd(*(int(row[0] - row[3]) for row in sys.record()[: sys.n]))
        require(den > 0, "identical returns")
    buckets = defaultdict(list)
    for i in range(den + 1):
        weight = Rational(i, den)
        pieces = []
        for c in parts:
            v = c.contribution(weight, t)
            if v is None:
                break
            if not v.is_zero_matrix:
                pieces.append((v, -v))
        else:
            sums = [[(j.T * g * x)[0] for x in pair] for pair in pieces]
            for bits in product(range(2), repeat=len(pieces)):
                if sum(row[b] for row, b in zip(sums, bits)) != 1:
                    continue
                x = sum((pair[b] for pair, b in zip(pieces, bits)), zeros(sys.n, 1))
                if integral(g * x):
                    assert norm2(x, g) == 1
                    buckets[tuple(u % 1 for u in x)].append((weight, x))
    return dict(buckets)


def polynomial(buckets, sys):
    """Independence polynomial of the incompatible residue classes.

    Bit i in conflict[h] excludes residue i when residue h is present.
    Compute coefficients by deletion and contraction with a memo table.
    """
    keys = sorted(buckets)
    g, t = sys.gram, sys.shift
    rows = [Matrix(key).T * g for key in keys]
    powers = [krylov(t, Matrix(key), sys.n) for key in keys]
    conflict = [
        sum(1 << j for j, col in enumerate(powers) if not integral(row * col)) for row in rows
    ]
    weights = [len(buckets[k]) for k in keys]
    mask = sum(1 << i for i, c in enumerate(conflict) if c & (1 << i) == 0)
    cache = {0: {0: 1}}

    def branch(s):
        i = max(
            (i for i in range(len(keys)) if s >> i & 1), key=lambda i: (s & conflict[i]).bit_count()
        )
        rest = s ^ (1 << i)
        return i, rest, rest & ~conflict[i]

    def compute(s):
        if s not in cache:
            i, rest, allowed = branch(s)
            result = compute(rest).copy()
            for k, value in compute(allowed).items():
                d = k + weights[i]
                result[d] = result.get(d, 0) + value
            cache[s] = result
        return cache[s]

    def visit(s, target, chosen):
        if target == 0:
            yield tuple(sorted(chosen))
        elif s:
            i, rest, allowed = branch(s)
            if target in compute(rest):
                yield from visit(rest, target, chosen)
            if target - weights[i] in compute(allowed):
                yield from visit(allowed, target - weights[i], chosen + [keys[i]])

    return compute(mask), visit(mask, sys.n, [])


def realize(sys, buckets, selection):
    """After acceptance, label a shell by its profile and coordinates."""
    entries = [x for key in selection for x in buckets[key]]
    entries.sort(key=lambda z: (z[0], tuple(z[1])))
    basis = Matrix.hstack(*(x for _, x in entries))
    labels = tuple(
        next(i for i, (_, x) in enumerate(entries) if x == sys.ports[:, j]) for j in (0, 1)
    )
    levels = tuple(t for t, _ in entries)
    return basis.T * sys.gram * sys.shift * basis, labels, levels


def outputs(word):
    """Yield the matrix, both marked labels, and the level per vertex."""
    try:
        sys = reconstruct(word)
        buckets = pool(sys)
    except Rejected:
        return
    _, winners = polynomial(buckets, sys)
    for hit in winners:
        yield realize(sys, buckets, hit)
