"""Matrix pencil of the integer construction, using exact rational entries."""
from itertools import combinations
from sympy import Matrix, zeros


def flatten(matrix):
    return matrix.reshape(matrix.rows * matrix.cols, 1)


class Pencil:
    """Store one map per free position, before any word is selected."""

    def __init__(self, layers, completion):
        n = len(layers)
        generators = []
        for u in range(n):
            # Dependent incident vectors contribute no new alternating products.
            incident = Matrix.hstack(*(m[:, u] for m in layers))
            basis = [incident[:, i] for i in incident.rref()[1]]
            part = [x * y.T - y * x.T for x, y in combinations(basis, 2)]
            if len(basis) == n:
                # Congruence by the invertible incident matrix takes the standard
                # skew basis to these generators. They span every skew matrix.
                generators = part
                break
            generators.extend(part)
        else:
            if generators:
                columns = Matrix.hstack(*(flatten(m) for m in generators))
                generators = [generators[i] for i in columns.rref()[1]]
        self.dimension = len(generators)
        self.zero = zeros(n*n, self.dimension)
        self.maps = []
        for k in range(completion.cols):
            unit = completion[:, k].reshape(n, n)
            self.maps.append(Matrix.hstack(*(flatten(unit * z - z * unit)
                                            for z in generators)) if generators else self.zero)

    def injective(self, bits):
        if len(bits) != len(self.maps) or any(x not in (0, 1) for x in bits):
            raise ValueError("Wrong word length or alphabet.")
        matrix = sum((m for bit, m in zip(bits, self.maps) if bit), self.zero)
        return matrix.to_DM().rank() == self.dimension
