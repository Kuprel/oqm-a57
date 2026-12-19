# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Decide and count productive frames using commuting translations over Q.

The count uses no list of graphs, graph ranking test or loop over edge words.
With no argument, cross-check against the submitted enumerator on small cases.
Pass a JSON integer symmetric matrix as an argument to test its eigenframe.
"""
from itertools import combinations
import json
from pathlib import Path
import sys

from sympy import Matrix, eye, zeros

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))


def kernel(matrix):
    """A rational nullspace with the basis vectors in columns."""
    return matrix.to_DM().to_field().nullspace().to_Matrix().T


def independent(matrix):
    return matrix[:, list(matrix.to_DM().rref()[1])]


def flat(a):
    return a.reshape(a.rows*a.cols, 1)


def compile_space(z):
    """Construct the loop-free part of the polynomial algebra of z."""
    n = z.rows
    if z.shape != (n, n) or n < 2 or z.T != z or not all(x.is_Integer for x in z):
        raise ValueError("Expected an integer symmetric matrix of order at least two")
    powers = [eye(n)]
    for _ in range(1, n):
        powers.append(powers[-1]*z)
    data = Matrix.hstack(*map(flat, powers))
    if data.to_DM().rank() != n:
        raise ValueError("The separator must have simple spectrum")
    if any(not any(data.row(i)) for i in range(n*n)):
        raise ValueError("Some vertex pair is uncovered")
    loops = data[[i*(n+1) for i in range(n)], :]
    if loops.to_DM().rank() != 2:
        raise ValueError("The diagonal map must have rank two")
    raw = data*kernel(loops)
    pivots = list(raw.T.to_DM().rref()[1])
    rule = raw*raw[pivots, :].inv()
    dims = [data[i*n:(i+1)*n, :].to_DM().rank() for i in range(n)]
    return rule, dims, [divmod(i, n) for i in pivots]


def binary_space(rule, n):
    """Kernel of the edge constraints in the group algebra of F_2^d."""
    size = 1 << rule.cols
    identity = eye(size)
    # P_i = (I - shift_i)/2. Disjoint shifts multiply by XOR of masks.
    shifts = [identity[[j ^ (1 << i) for j in range(size)], :] for i in range(rule.cols)]
    free = [(identity-x)/2 for x in shifts]
    h = zeros(size)
    for u, v in combinations(range(n), 2):
        p = sum((a*b for a, b in zip(rule.row(u*n+v), free) if a), zeros(size))
        f = p*p-p
        h += f*f
    k = kernel(h)
    pivots = list(k.T.to_DM().rref()[1])
    inverse = k[pivots, :].inv()
    compressed = [inverse * (e[pivots, :]*k) for e in free]
    return k, compressed


def family(z):
    """Return the exact count and a basis for the good character space."""
    n = z.rows
    rule, dims, coords = compile_space(z)
    k, free = binary_space(rule, n)
    b = k.cols
    edge = [sum((x*y for x, y in zip(rule.row(i), free) if x), zeros(b)) for i in range(n*n)]
    m = Matrix.vstack(*(Matrix.hstack(*edge[i*n:(i+1)*n]) for i in range(n)))
    bad = zeros(b, 0)
    for u, r in enumerate(dims):
        walk = [eye(n*b)[:, u*b:(u+1)*b]]
        for _ in range(1, r):
            walk.append(m*walk[-1])
        defects = kernel(Matrix.hstack(*walk))
        if defects.cols:
            projections = [defects[i*b:(i+1)*b, :] for i in range(r)]
            bad = independent(Matrix.hstack(bad, *projections))
    number = b-bad.cols
    # In compressed coordinates the inner product is weighted by k^T k.
    good = k*kernel(bad.T*k.T*k)
    assert good.cols == number
    return number, good, rule, coords, b


def outputs(result):
    """Split only the surviving subspace into characters, then read their edges."""
    number, good, rule, coords, _ = result
    if number == 0:
        return
    n = rule.cols + 2
    paths = [(good, [])]
    for j in range(len(coords)):
        branches = []
        for sub, bits in paths:
            shift = sub[[i ^ (1 << j) for i in range(sub.rows)], :]
            for bit in (0, 1):
                part = independent(sub + (1-2*bit)*shift)
                if part.cols:
                    branches.append((part, bits+[bit]))
        paths = branches
    assert len(paths) == number
    for line, bits in paths:
        assert line.cols == 1
        a = (rule*Matrix(bits)).reshape(n, n)
        assert a.T == a and not any(a.diagonal()) and set(a) <= {0, 1}
        yield a


def separate(a):
    """Witness from the proof, used only to test known examples."""
    n = a.rows
    cube = a**3
    if len(cube.charpoly().sqf_part().all_coeffs()) == n+1:
        return cube
    # Among the reference examples only C4 needs a tie broken.
    assert n == 4 and a*a*a == 4*a
    side = [v for v in range(n) if not a[0, v]]
    assert len(side) == 2
    s = eye(n)[:, side[0]] - eye(n)[:, side[1]]
    return cube+s*s.T


def check():
    import networkx as nx
    from census import winners
    from layers import Table, integer_basis, recover
    from crosscheck import commutant_rank

    def verify(z, source=None):
        n = z.rows
        result = family(z)
        got = {tuple(a) for a in outputs(result)}
        if source is not None:
            layers = integer_basis(source, recover(source))
            assert tuple(source) in got
        else:
            # A scalar shift keeps the third example inside the old alphabet.
            layers = [z**i for i in range(n)]
            if layers[2][2, 2] > n**(n-1):
                layers[2] -= 2*eye(n)
        old = Table(layers)
        expected = {tuple(old.complete(bits)) for bits, _ in old.words()}
        assert got == expected and len(got) == result[0]
        for data in got:
            a = Matrix(n, n, data)
            g = nx.empty_graph(n)
            g.add_edges_from((i, j) for i, j in combinations(range(n), 2) if a[i, j])
            assert nx.is_connected(g) and commutant_rank(g) == 2
        return result[4], result[0]

    print("graph       binary    valid")
    total = 0
    for code in winners():
        g = nx.from_graph6_bytes(code.encode())
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        b, count = verify(separate(a), a)
        print(f"{code:<10}  {b:5}    {count:5}", flush=True)
        total += count
    # Three genuinely empty frames. Their simple, covered separators have
    # rank-two diagonal map. In dimension three any output would be P3.
    empty = 0
    for d in [1, 2, 3]:
        z = Matrix([[0, 0, 1], [0, 0, 1], [1, 1, d]])
        assert verify(z) == (1, 0)
        empty += 1
    # A rank-two frame whose only nonzero binary completion is K3.
    # Its repeated energy has overlapping support and must be rejected.
    z = Matrix([[1, 0, 1], [0, 1, 1], [1, 1, 0]])
    assert verify(z) == (2, 0)
    print(f"{total} labelled outputs matched. {empty+1} covered but empty families detected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    if len(sys.argv) == 1:
        check()
    else:
        result = family(Matrix(json.loads(Path(sys.argv[1]).read_text())))
        print(f"{result[0]} connected outputs from {result[4]} binary completions.")
        for a in outputs(result):
            print(json.dumps(a.tolist(), default=int))
