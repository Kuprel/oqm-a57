# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Read the five input integers in Lean and check the four-state example.

Run with python3 -I examples/jepa-witness.py. Only the standard library is
needed. The proof hints, generated tag table and C++ generator are unused.
"""

import ast
import re
from pathlib import Path


def integer(node):
    """Only integer literals, sums and left shifts occur in the input."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.BinOp):
        x, y = integer(node.left), integer(node.right)
        if isinstance(node.op, ast.Add):
            return x + y
        if isinstance(node.op, ast.LShift) and 0 <= y <= 32768:
            return x << y
    raise ValueError("Invalid input mask")


def transform(mask):
    if not 0 <= mask < 1 << 32768:
        raise ValueError("Unexpected mask length")
    v = list(map(int, f"{mask:032768b}"[::-1]))
    for j in range(15):
        h = 1 << j
        for i in range(32768):
            if i & h == 0:
                v[i], v[i + h] = v[i] + v[i + h], v[i] - v[i + h]
    return v


def main():
    source = (Path(__file__).resolve().parents[1] / "Witness/Example.lean").read_text(encoding="utf-8")
    prefix = source.split("def graphData", 1)[0]
    rows = re.findall(
        r"^def src([a-e]) : Nat :=\s*(.*?)\n\n", prefix, re.MULTILINE | re.DOTALL
    )
    if [name for name, _ in rows] != list("abcde"):
        raise ValueError("Expected the five graph inputs")
    masks = [
        integer(ast.parse(x.replace("<<<", "<<"), mode="eval").body) for _, x in rows
    ]
    if masks[4] & 1:
        raise ValueError("Loop in a layer")
    keys = set()
    for a, b, c, d, e in zip(*map(transform, masks), strict=True):
        x = a * a - d * d
        s = a * a + b * b + c * c + d * d
        t = abs(a * d - b * c)
        if not (x and b * b - c * c == 3 * x):
            raise ValueError("Squared eigenvector condition failed")
        if not (
            (s + 2 * t) % 16 == (s - 2 * t) % 16 == 8
            and (s * s - 4 * t * t) % 512 == 320
        ):
            raise ValueError("Irreducibility check failed")
        keys.add((e, s, t))
    a, b, c, d, e = map(int.bit_count, masks)
    degrees = (e + a + b, e + c + d, e + a + c, e + b + d)
    if len(keys) != 32768 or degrees != (43733, 43709, 43715, 43727):
        raise ValueError("Repeated quartic or unexpected degrees")
    print(f"{len(keys)} distinct irreducible quartics. Vertex degrees {degrees}.")


if __name__ == "__main__":
    main()
