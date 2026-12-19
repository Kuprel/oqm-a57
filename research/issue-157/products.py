# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""A quadratic test and a second exact generator for a specified frame."""
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

from sympy import Matrix, eye, zeros

from families import compile_space, kernel, separate


def lift(rule):
    """Return the space of symmetric X satisfying f X f^T = f diag(X)
    for every edge evaluation f. Columns parametrize upper triangles of X.
    """
    d = rule.cols
    pairs = list(combinations_with_replacement(range(d), 2))
    if not d:
        return zeros(0), pairs, [], []
    constraints = Matrix.hstack(*[
        rule[:, i].multiply_elementwise(rule[:, j]) * (1 + int(i != j))
        - (rule[:, i] if i == j else zeros(rule.rows, 1)) for i, j in pairs
    ])
    space = kernel(constraints)
    diag = [index for index, (i, j) in enumerate(pairs) if i == j]
    # Pick independent diagonal coordinates, then finish with off-diagonals.
    order = diag + [index for index, (i, j) in enumerate(pairs) if i != j]
    pivots = [order[i] for i in space[order, :].T.to_DM().rref()[1]]
    free = [i for i in pivots if i in diag]
    extra = [i for i in pivots if i not in diag]
    if pivots:
        space = space*space[pivots, :].inv()
    assert space[diag, len(free):] == zeros(d, len(extra))
    return space, pairs, diag, extra


def split(space, pairs, diag, extra):
    """Use the lifted linear equations, trying only the k unknown products."""
    d, k = len(diag), len(extra)
    r = space.cols-k
    if r == 0:
        return
    indices = {p: i for i, p in enumerate(pairs)}
    for b in product((0, 1), repeat=k):
        first = space[:, r:]*Matrix(b) if k else zeros(len(pairs), 1)
        x = Matrix.hstack(first, space[:, :r])
        z = x[diag, :]
        include = Matrix.vstack(eye(r+1)[:1, :], z)
        parts = [(zeros(0, r+1), eye(r+1))]
        for i in range(d):
            entries = [indices[min(i, j), max(i, j)] for j in range(d)]
            t = Matrix.vstack(z[i, :], x[entries, :])
            branches = []
            for prefix, _ in parts:
                for op in (t, t-include):
                    equations = Matrix.vstack(prefix, op)
                    sub = kernel(equations)
                    if sub.cols:
                        branches.append((equations, sub))
            assert sum(p.cols for _, p in branches) <= r+1
            parts = branches
        for _, line in parts:
            assert line.cols == 1 and line[0, 0]
            yield z*line / line[0, 0]


def completions(rule, *, force_split=False):
    """Generate binary members. Use the shorter of the two bounds."""
    space, pairs, diag, extra = lift(rule)
    r, k = space.cols-len(extra), len(extra)
    if r == 0:
        yield zeros(rule.cols, 1)
        return
    if force_split or (r+1)*2**k <= 2**r:
        for z in split(space, pairs, diag, extra):
            assert set(rule*z) <= {0, 1}
            yield z
    else:
        for word in product((0, 1), repeat=r):
            z = space[diag, :r]*Matrix(word)
            if set(rule*z) <= {0, 1}:
                yield z


def generate(z, *, force_split=False):
    """Independent local walk tests, with no character matrices."""
    rule, dims, _ = compile_space(z)
    n = z.rows
    for word in completions(rule, force_split=force_split):
        a = (rule*word).reshape(n, n)
        for u, rank in enumerate(dims):
            columns = [eye(n)[:, u]]
            for _ in range(1, rank):
                columns.append(a*columns[-1])
            if Matrix.hstack(*columns).to_DM().rank() != rank:
                break
        else:
            yield a


def parameters(rule):
    space, _, _, extra = lift(rule)
    return space.cols-len(extra), len(extra)


def check():
    import networkx as nx
    from census import winners
    from families import family, outputs
    from crosscheck import example_layers
    from layers import Table

    total = 0
    print("graph         r    k    outputs")
    for code in winners():
        g = nx.from_graph6_bytes(code.encode())
        a = Matrix([[int(g.has_edge(i, j)) for j in g] for i in g])
        z = separate(a)
        rule, _, _ = compile_space(z)
        r, k = parameters(rule)
        gold = {tuple(x) for x in outputs(family(z))}
        result = list(generate(z))
        assert len(result) == len(gold) and {tuple(x) for x in result} == gold
        print(f"{code:<10} {r:4} {k:4} {len(gold):8}", flush=True)
        total += len(result)
    assert total == 28
    # A covered but empty frame with a nonzero binary matrix, and another
    # with all three diagonal levels distinct and no nonzero binary matrix.
    for z, rk in [(Matrix([[1, 0, 1], [0, 1, 1], [1, 1, 0]]), (1, 0)),
                  (Matrix([[0, 2, 1], [2, 0, 0], [1, 0, 0]]), (0, 0))]:
        assert parameters(compile_space(z)[0]) == rk
        assert list(generate(z, force_split=True)) == []
    assert list(generate(Matrix([[0, 1], [1, 1]]))) == []
    a = Table(example_layers()).complete(tuple(map(int, "01011001110000")))
    assert parameters(compile_space(separate(a))[0]) == (14, 83)
    print("Product test: 28 outputs matched. Both empty frames and order two rejected.")
    print("16-vertex example: r=14, k=83.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    if len(sys.argv) == 1:
        check()
    else:
        z = Matrix(json.loads(Path(sys.argv[1]).read_text()))
        r, k = parameters(compile_space(z)[0])
        print(f"r={r}, k={k}, at most {min(2**r, (r+1)*2**k)-1} labelled outputs.")
        count = 0
        for a in generate(z):
            count += 1
            print(json.dumps(a.tolist(), default=int))
        print(f"{count} connected outputs.")
