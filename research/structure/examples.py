# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Independent arithmetic checks of the structural classification.

Run uv run examples.py with --sweep for all small separator tests.
The search on field inputs is independent of the order-only mesh algorithm.
All roots, signs, projections, lattice calculations and comparisons are exact.
"""

from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

import networkx as nx
from sympy import Matrix, Rational, sqrt

from algebra import Family, read_frame
from codes import Alphabet, examples
from coefficient import Polynomial
from subgroups import Pairing

ROOT = Path(__file__).resolve().parents[2]
sys.path.extend([str(ROOT), str(ROOT / "research" / "issue-157")])
from census import winners
from crosscheck import commutant_rank
from families import family, outputs, separate
from sweep import eligible


def graph(a):
    g = nx.empty_graph(a.rows)
    g.add_edges_from((i, j) for i, j in combinations(g, 2) if a[i, j])
    return g


def matrix(g):
    return Matrix([[int(v in g[u]) for v in g] for u in g])


def classes(matrices):
    reps = []
    for a in matrices:
        g = graph(a)
        if not any(nx.is_isomorphic(g, h) for h in reps):
            reps.append(g)
    return reps


def compute(f, *, ranks=True):
    """Compare two reductions with direct products and nearest points."""
    f = f.normalized()
    cell = f.cell
    if f.n <= 8:
        # Choose the atoms before assembling any candidate.
        atoms = cell.atoms_by_shortest(f.n*(f.n-1))
    else:
        atoms = cell.atoms_by_cell(cell.nearest())
    polynomial = Polynomial(cell, atoms)
    coeff = polynomial.reduce(f)
    alternate = polynomial.alternate(f)
    assert bool(coeff) == bool(alternate)
    # Independent evaluation starts here.
    again, sums, valid = f.solve()
    assert again == atoms
    polynomial.check(coeff, cell, sums, valid, product=f.product)
    polynomial.check(alternate, cell, sums, valid)
    place = f.orientation()
    if valid:
        assert place is not None
    drawings = [f.draw(v) for v in valid]
    assert len(drawings) == len({tuple(a) for a in drawings})
    if ranks:
        for a in drawings:
            g = graph(a)
            assert matrix(g) == a and nx.is_connected(g) and commutant_rank(g) == 2
    stats = (len(atoms), sum(sums.values()), len(sums), len(coeff), len(drawings))
    return drawings, stats, polynomial, coeff, place


def capacity():
    # Unit row lengths and two or more active factors at either level.
    # The first field still carries too much mass at the first endpoint.
    a = Alphabet.from_scalars([0, 1], [2, 2], [Rational(1, 3), 1, None])
    q = Rational(1, 4)
    assert a.loads == ((3*q, q, 0), (q, q, 2*q)) and not a.fits
    try:
        Pairing(a)
    except ValueError as exc:
        assert "Capacity fails" in str(exc)
    else:
        raise AssertionError("Overfull level passed")
    print("Rejected before subgroup choice. Two rows need 2 times 3/4 on one field.")


def arithmetic():
    expected = {"sqrt2": (nx.path_graph(3), [-32]),
                "golden": (nx.path_graph(4), [400]),
                "rational": (nx.cycle_graph(4), [-4096, 4096]),
                "empty": (None, []),
                "interior": (None, [])}
    for name, alphabet, place in examples():
        pairing = Pairing(alphabet)
        if name == "interior":
            assert pairing.invariants == (21, 21)
            assert alphabet.loads[1] == (Rational(1, 3), Rational(2, 7), Rational(8, 21))
        direct = list(alphabet.bases(place))
        via_group = list(pairing.enumerate(place, anchor=True))
        assert len(direct) == len(via_group) == 1
        f = via_group[0]
        assert direct[0].x == f.x
        pairing.subgroup(f)
        alphabet.check_lattice(f)
        drawings, stats, _, coeff, orientation = compute(f)
        target, values = expected[name]
        assert orientation == place and sorted(coeff.values()) == values
        if target is None:
            assert not drawings and stats[0] == 1
        else:
            assert len(drawings) == 1 and nx.is_isomorphic(graph(drawings[0]), target)
        print(name, "invariants", pairing.invariants, "coefficients", values, "counts", stats)


def circle():
    key = Matrix([[12, -12, 1, 1], [-12, 12, 1, 1], [1, 1, 0, 0], [1, 1, 0, 0]])
    cycle = Matrix([[0, 0, 1, 1], [0, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 0]])
    f = read_frame(key)
    assert f.normalized() is f
    drawings, stats, poly, coeff, _ = compute(f)
    bit, = [b for b, x in zip(poly.bits, poly.xs, strict=True) if f.draw(x) == cycle]
    assert stats == (2, 4, 4, 2, 1) and drawings == [cycle]
    assert coeff == {bit: -4096, 3: 4096}
    assert list(outputs(family(key))) == drawings
    print("Pages 3 and 21 agree. The cycle gives -4096, both pieces give 4096, the full sum fails.")


def sixteen():
    # Arithmetic input only. Each t is the second power-basis vector
    # in the field with polynomial T^2 + (d/b)T - 1.
    slopes = ((1, 3), (3, 1), (-1, 1), (1, -1), (-1, 3), (1, 1), (-3, 1), (-1, -1))
    ratios = [((sqrt(4+c*c)-c)/2)**2 for d, b in slopes for c in [Rational(d, b)]]
    a = Alphabet.from_scalars([0, 1], [8, 8], ratios)
    assert all(all(w == Rational(1, 8) for w in row) for row in a.loads)
    p = Pairing(a)
    assert p.invariants == (2,)*12 + (4,)*4 and p.order == 2**20 and p.target == 1024
    words = [sum(1 << i for i in range(8) if (i & u).bit_count() % 2) for u in range(8)]
    x = Matrix.hstack(*(a.k.change_signs(root, m) for root in a.roots for m in words))
    f = Family(a.k, [0]*8 + [1]*8, x)
    assert f.normalized() is f
    p.subgroup(f)
    a.check_lattice(f)
    drawings, stats, _, _, orientation = compute(f)
    assert orientation == (0, 1) and len(classes(drawings)) == 4
    assert stats[:3] == (15, 324, 308) and stats[-1] == 8
    assert all(a.charpoly().as_poly().is_sqf for a in drawings)
    # Check the common product and average by rational trace formulas.
    assert all(a*b == b*a for a, b in combinations(drawings, 2))
    sq = Matrix.hstack(*f.squares)
    average = sq.T*f.algebra.unit_form(f.algebra.square(f.delta))*sq
    assert average.rank() == 2 and all(sum(row) == 1 for row in average.tolist())
    print("Sixteen vertices, pairing order", p.order, "counts", stats, "4 isomorphism classes")


def known():
    total = 0
    for code in winners():
        g = nx.from_graph6_bytes(code.encode())
        a = matrix(g)
        z = separate(a)
        f = read_frame(z)
        assert f.normalized() is f
        alphabet = Alphabet.from_family(f)
        Pairing(alphabet).subgroup(f)
        alphabet.check_lattice(f)
        drawings, stats, _, _, _ = compute(f)
        assert a in drawings
        assert {tuple(x) for x in drawings} == {tuple(x) for x in outputs(family(z))}
        print(code, stats)
        total += len(drawings)
    assert total == 28
    print("All nine reference families agree, 28 outputs counted with visits.")


def sweep(n, alphabet):
    """Compare exact families on all eligible spaces in a finite small box."""
    pairs = list(combinations_with_replacement(range(n), 2))
    spaces, found = set(), set()
    shaped = productive = 0
    for weights in product(alphabet, repeat=len(pairs)):
        item = eligible(n, pairs, weights)
        if item is None:
            continue
        z, _, key = item
        if key in spaces:
            continue
        spaces.add(key)
        f = read_frame(z)
        assert f.normalized() is f
        drawings, _, _, _, orientation = compute(f, ranks=False)
        shaped += orientation is not None
        productive += bool(drawings)
        got = {tuple(a) for a in drawings}
        assert got == {tuple(a) for a in outputs(family(z))}
        assert not found & got
        found |= got
    edges = list(combinations(range(n), 2))
    census = set()
    for bits in product((0, 1), repeat=len(edges)):
        g = nx.empty_graph(n)
        g.add_edges_from(e for b, e in zip(bits, edges) if b)
        if nx.is_connected(g) and commutant_rank(g) == 2:
            census.add(tuple(matrix(g)))
    assert len(census) == {3: 3, 4: 21}[n]
    if n == 4 and min(alphabet) == -1:
        cycles = {a for a in census if all(sum(a[i*n:(i+1)*n]) == 2 for i in range(n))}
        assert len(cycles) == 3 and found == census - cycles
    else:
        assert found == census
    print("n", n, "range", tuple(alphabet), "spaces", len(spaces), "shape", shaped,
          "productive", productive, "graphs", len(found), "missing", len(census-found))
    return len(spaces)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = ArgumentParser()
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    print("Counts give atoms, cliques, distinct sums, nonzero coefficients and outputs.")
    capacity()
    arithmetic()
    circle()
    known()
    sixteen()
    if args.sweep:
        total = sweep(3, range(-2, 3)) + sweep(4, range(-1, 2)) + sweep(4, range(3))
        print("Matching family computations on", total, "spaces counted across the three boxes.")
    print("Exact examples passed.")
