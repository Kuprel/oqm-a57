"""The finite pairing on pages 11 and 14, in column Hermite normal form.

The subgroup search uses residue generators of the entire sign alphabet.
Their integral span is forced for a saturated set of unit roots. The
reference search in codes.py instead checks pairs of unit roots directly.
"""

from collections import deque
from math import isqrt, prod

from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

from algebra import Family, columns, require
from lattice import dual


def integral(m):
    return all(x.is_Integer for x in m)


def hnf(m):
    assert integral(m)
    return hermite_normal_form(Matrix(m.tolist()))


class Pairing:
    def __init__(self, alphabet):
        self.alphabet = a = alphabet
        require(a.fits, "Capacity fails before the subgroup search")
        gens = []
        for x in a.roots:
            gens.append(x)
            for j in a.k.active(x):
                gens.append(x-a.k.change_signs(x, 1 << j))
        # R is the dual of the dual for the coordinate dot product.
        self.inverse = dual(Matrix.hstack(*gens)).T
        self.r = self.inverse.inv()
        self.gram = self.r.T*a.form*self.r
        index = self.gram.inv()
        require(integral(index), "The dual of the alphabet span is not contained in it")
        self.base = hnf(index)
        self.order = int(self.base.det())
        self.target = isqrt(self.order)
        require(self.target**2 == self.order, "The finite pairing has nonsquare order")
        self.invariants = tuple(abs(int(x)) for x in smith_normal_form(index, domain=ZZ).diagonal()
                                if abs(int(x)) > 1)
        assert prod(self.invariants) == self.order

    def subgroup(self, family):
        """Verify the canonical inverse including the self-duality equations."""
        h = hnf(self.inverse*family.x)
        assert integral(h.inv()*self.base)
        assert integral(h.T*self.gram*h)
        assert h.det() == self.target
        assert hnf((h.T*self.gram).inv()) == h
        assert family.x.T*self.alphabet.form*family.x == eye(family.n)
        return h

    def enumerate(self, place, *, anchor=False):
        a = self.alphabet
        roots = list(a.oriented(place))
        coords = self.inverse*Matrix.hstack(*(x for _, x in roots))
        assert integral(coords)
        # At each node H is the preimage in Z^n of an isotropic subgroup.
        # Start with the trivial subgroup, optionally adjoining one fixed line.
        start = hnf(self.base.row_join(coords[:, 0])) if anchor else self.base
        to_visit = deque([start])
        seen = {tuple(start)}
        while to_visit:
            h = to_visit.popleft()
            included = h.inv()*coords
            if h.det() == self.target:
                # Size and isotropy imply C = C^perp. Check directly as well.
                assert hnf((h.T*self.gram).inv()) == h
                kept = [roots[i] for i, x in enumerate(columns(included)) if integral(x)]
                ids = [i for i, _ in kept]
                if tuple(ids.count(i) for i in range(len(a.levels))) != a.counts:
                    continue
                f = Family(a.k, [a.levels[i] for i in ids],
                           Matrix.hstack(*(x for _, x in kept)))
                assert self.subgroup(f) == h
                yield f
                continue
            assert h.det() > self.target and h.det() % self.target == 0
            values = h.T*self.gram*coords
            for j, v in enumerate(columns(coords)):
                if not integral(included[:, j]) and integral(values[:, j]):
                    new = hnf(h.row_join(v))
                    if tuple(new) not in seen:
                        seen.add(tuple(new))
                        to_visit.append(new)

