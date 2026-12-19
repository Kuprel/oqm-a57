"""Construct the integral unit lattices using the finite sign alphabets.

from_scalars takes rational levels with multiplicities and one endpoint
ratio per field. The lower-level constructor also accepts polynomials
and local roots in power bases. Field signs, including the signs visible at the Perron place,
are handled here. No adjacency matrix is an input to the construction.
"""
from itertools import product
from math import lcm

from sympy import Float, Matrix, Rational, primitive_element, sqrt, sympify, zeros

from algebra import Family, Fields, T, eval_sign, require


class Alphabet:
    def __init__(self, polys, levels, counts, roots):
        self.k = k = Fields(polys)
        self.levels = h = tuple(map(Rational, levels))
        self.counts = tuple(counts)
        require(len(set(h)) == len(h) == len(counts) == len(roots), "Distinct levels")
        require(h[0] == 0 and h[-1] == 1 and h == tuple(sorted(h)), "Ordered endpoints")
        require(all(isinstance(v, int) and v > 0 for v in counts) and sum(counts) == k.n,
                "Wrong multiplicities")
        self.roots = x = [Matrix([Rational(c) for c in z]) for z in roots]
        require(all(z.shape == (k.n, 1) for z in x), "Root size")
        d = list(map(k.square, x))
        require(d[0] != d[-1], "Flat")
        require(all(di == (1-t)*d[0]+t*d[-1] for di, t in zip(d, h)), "Root squares")
        for s in k.blocks:
            pivot = d[0] if any(d[0][s, :]) else d[-1]
            require(pivot[s, :] == k.one[s, :], "Pivot normalization")
        self.delta = k.mul(sum((m*a for m, a in zip(counts, d)), zeros(k.n, 1))).inv()*k.one
        self.form = k.unit_form(self.delta)
        require(all((k.trace*k.mul(self.delta)*a)[0] == 1 for a in (d[0], d[-1])),
                "The two endpoints must be units")
        self.common = set.intersection(*(set(k.active(z)) for z in x))
        require(self.common, "No full-support place")

        # Trace over each field gives the sum over its real places.
        weighted = k.trace*k.mul(self.delta)
        self.loads = tuple(tuple((weighted[:, s]*a[s, :])[0] for s in k.blocks) for a in d)
        self.fits = all(sum(row) == 1 and m <= sum(1 for w in row if w > 0)
                        and all(0 <= m*w <= 1 for w in row)
                        for m, row in zip(self.counts, self.loads, strict=True))

    @classmethod
    def from_scalars(cls, levels, counts, ratios):
        """Pages 9–10, starting at the chosen scalars. None means infinity.

        Construct each field from its nonnegative radicals. The defining
        polynomial is made monic. Coordinates in the primitive element are
        returned in descending order, so reverse and pad them. This routine
        takes the scalars directly and does not enumerate the large finite
        superset on page 8 or test membership in that superset.
        """
        ts = tuple(map(Rational, levels))
        require(len(ts) >= 2 and min(ts) == 0 and max(ts) == 1, "Endpoint levels")
        polys, roots = [], [[] for _ in ts]
        for ratio in ratios:
            if ratio is None:
                squares = ts
            else:
                r = sympify(ratio)
                require(not r.has(Float) and r.is_nonnegative is True, "Exact nonnegative ratio")
                squares = [1-t+t*r for t in ts]
            values = [sqrt(z) for z in reversed(squares)]
            f, _, coeffs = primitive_element(values, T, ex=True, polys=True)
            polys.append(list(reversed(f.monic().all_coeffs())))
            for row, coeff in zip(roots, reversed(coeffs), strict=True):
                row.extend(Rational(c) for c in reversed(coeff))
                row.extend([0]*(f.degree()-len(coeff)))
        return cls(polys, ts, counts, roots)

    @classmethod
    def from_family(cls, f):
        h = sorted(set(f.levels))
        return cls(f.algebra.polys, h, [f.levels.count(t) for t in h],
                   [tuple(f.x[:, f.levels.index(t)]) for t in h])

    def unsigned(self, i):
        """One square root up to overall sign, for every independent sign word."""
        z = self.roots[i]
        active = self.k.active(z)
        for flags in product((0, 1), repeat=len(active)-1):
            mask = sum(b << j for b, j in zip(flags, active[1:]))
            yield self.k.change_signs(z, mask)

    def places(self):
        for j in sorted(self.common):
            for b in range(len(self.k.polys[j])-1):
                yield j, b

    def oriented(self, place):
        j, b = place
        require(j in self.common, "A vanishing class at the proposed positive column")
        s = self.k.blocks[j]
        signs = [eval_sign(self.k.polys[j], z[s, :], b) for z in self.roots]
        for i, z in enumerate(self.roots):
            for v in self.unsigned(i):
                same = v[s, :] == z[s, :]
                yield i, v if same == (signs[i] == 1) else -v

    def bases(self, place):
        """Enumerate integral collections, anchored to fix simultaneous signs.

        Requiring a particular sign word in the first class removes duplicates
        from global sign changes of field components. Other duplications can
        remain. This is intended for small, unguided arithmetic examples.
        """
        items = list(self.oriented(place))
        start = items[0][1]
        z = Matrix.hstack(*(v for _, v in items))
        gram = z.T*self.form*z
        good = [{j for j in range(len(items)) if gram[i, j].is_Integer}
                for i in range(len(items))]
        targets = [i for i, m in enumerate(self.counts) for _ in range(m)]

        def visit(chosen, live):
            d = len(chosen)
            if d == self.k.n:
                yield Family(self.k, [self.levels[j] for j in targets],
                             Matrix.hstack(*[items[i][1] for i in chosen]))
                return
            i = targets[d]
            available = [j for j in sorted(live) if items[j][0] == i and j > chosen[-1]]
            todo = targets[d:].count(i)
            for j in available[:len(available)-todo+1] if len(available) >= todo else ():
                yield from visit(chosen+[j], live & good[j])

        assert items[0][0] == 0 and start == z[:, 0]
        yield from visit([0], good[0])

    def check_lattice(self, f):
        """Recover all roots selected by membership in the integral lattice."""
        all_roots = [(i, z) for i in range(len(self.levels)) for z in self.unsigned(i)]
        changes = f.x.T*self.form*Matrix.hstack(*(z for _, z in all_roots))
        den = lcm(*(int(x.q) for x in changes))
        assert all(v.is_Integer for v in changes*den)
        kept = set()
        for j, (i, z) in enumerate(all_roots):
            col = changes[:, j]
            if all(v.is_Integer for v in col):
                assert col.dot(col) == 1
                u = next(u for u, v in enumerate(col) if v)
                assert f.levels[u] == self.levels[i] and (z == f.x[:, u] or z == -f.x[:, u])
                kept.add(u)
        assert len(kept) == self.k.n
        return len(all_roots), den


def examples():
    """Arithmetic seeds. No graph, separator or vertex sign words supplied."""
    yield "sqrt2", Alphabet.from_scalars([0, 1], [2, 1], [0, 2]), (1, 1)
    yield "golden", Alphabet.from_scalars([0, 1], [2, 2],
                                         [(3+sqrt(5))/2, (3-sqrt(5))/2]), (0, 1)
    yield "rational", Alphabet.from_scalars([0, 1], [2, 2], [1, 1, 0, None]), (0, 0)
    yield "empty", Alphabet.from_scalars([0, 1], [2, 1], [1, 0, 4]), (0, 0)
    yield "interior", Alphabet.from_scalars([0, Rational(3, 8), 1], [1, 1, 1],
                                            [1, 9, Rational(1, 25)]), (0, 0)
