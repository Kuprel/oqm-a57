# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx==3.7", "sympy==1.14.0"]
# ///
"""Compare the two independent directions up to isomorphism."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO

import networkx as nx

from census import winners
from generate import generate


def main():
    report = StringIO()
    with redirect_stdout(report):
        graphs = generate()
    if report.getvalue() != (Path(__file__).parent / "output/generation.txt").read_text():
        raise AssertionError("The forward enumeration changed.")
    count = 0
    for name in winners():
        g = nx.from_graph6_bytes(name.encode())
        matches = [h for h in graphs if nx.is_isomorphic(g, h)]
        if len(matches) != 1:
            raise AssertionError((name, len(matches)))
        h = matches[0]
        print(name, "=", nx.to_graph6_bytes(h, header=False).decode().strip())
        graphs.remove(h)
        count += 1
    if graphs or count != 9:
        raise AssertionError((count, len(graphs)))
    print("All nine census classes generated, with no extra classes.")


if __name__ == "__main__":
    main()
