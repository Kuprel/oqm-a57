# Worked examples for the earlier occurrence test

> These are the worked examples for [submission #161](https://github.com/jpbruneton/open_quantum_problems/issues/161). The coefficient gives a finite test for one basis. The claim that it alone determines which bases occur has been withdrawn. See the [current results](README.md) and [proof guide](BOUNDARY.md).

[Manuscript](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf) · [Proof guide](STRUCTURE.md) · [Exact arithmetic transcript](output/structure-examples.txt)

## What is proved about the four-cycle

The [circle example](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=3) distinguishes diagonalization from occurrence as a split basis. Even with the binary matrices held fixed, the answer changes. Under $a^2+b^2=1/2$, [`A57.FourFrame.cycle_bases`](A57/AllBases.lean#L100) characterizes the occurring bases in the circle by $ab=0$. At an axis point [`A57.FourFrame.coefficient_cycle`](A57/CoefficientExample.lean#L66) gives $-4096$ and [`A57.FourFrame.coefficient_both`](A57/CoefficientExample.lean#L104) gives $4096$. A nonzero coefficient on a pair can come from a proper subcollection that works even when the pair's sum fails. [`A57.FourFrame.extracted`](A57/FourKey.lean#L48) identifies the full family of the specified integer key.

The [Lean example](research/structure/Demo.lean) runs the complete rational listing at orders zero and one. At order four it checks **one** choice of parameters at $K=1$, band zero. It searches every sign extension for that choice and checks that the target key occurs among the 128 leaves. For one chart it verifies a ball of size nine, two atoms and four sums, of which exactly one survives. It rejects the unshifted input and a singular chart. This tests parts of the computation at a small band count. The all-orders completeness proof uses $K\ge245760$.

```sh
lake build A57.Structure
lake env lean --run research/structure/Demo.lean
```

## Independent arithmetic checks

Run from the project root with [uv](https://docs.astral.sh/uv/). The script pins SymPy and NetworkX.

```sh
uv run research/structure/examples.py --sweep
```

[The script](research/structure/examples.py) starts the following examples from chosen levels, multiplicities and endpoint ratios. It computes field polynomials, normalized weights and the vector pool by exact arithmetic. The routine accepts the chosen scalars directly. It does not enumerate or test membership in the very large bounding alphabet on page 8. An empty result in this table concerns the indicated input and orientation.

| Levels | Multiplicities | Ratios | Outcome |
| --- | --- | --- | --- |
| $0,1$ | $2,2$ | $1/3,1,\infty$ | Rejected by the capacity test before forming a subgroup |
| $0,1$ | $2,1$ | $0,2$ | $P_3$, coefficient $-32$ |
| $0,1$ | $2,2$ | $(3+\sqrt5)/2,(3-\sqrt5)/2$ | $P_4$, coefficient $400$ |
| $0,1$ | $2,2$ | $1,1,0,\infty$ | $C_4$, coefficients $-4096$ and $4096$ |
| $0,1$ | $2,1$ | $1,0,4$ | An orthogonal basis with no output |
| $0,3/8,1$ | $1,1,1$ | $1,9,1/25$ | An orthogonal basis with no output |

In the first row each level has unit total mass and at least two active fields. The first field at level zero has mass $3/4$. Two rows would require $3/2$ there, violating [page 10](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=10). In the last row the pairing group has invariant factors $21,21$. The mass at the interior level is $(1/3,2/7,8/21)$. Here a subgroup and labelling exist but all coefficients vanish.

[The scalar calculation](research/structure/codes.py) fixes a sign representative for the first row. [The subgroup calculation](research/structure/subgroups.py) enumerates using Hermite normal form and checks self-perpendicularity. For the five passing cases, direct enumeration of integral pairings between roots gives the same anchored basis. [Field arithmetic](research/structure/algebra.py), [lattice enumeration](research/structure/lattice.py) and [coefficient reduction](research/structure/coefficient.py) then determine the outcomes. The script compares the signed reduction with direct products and checks surviving graphs by solving the symmetric commutant equations.

## A larger family and cross-checks

For the 16-vertex example, eight endpoint ratios determine eight quadratic factors. The script supplies sign words from the binary triples to specify a subgroup and verifies it has order $1024$ in a pairing group of order $2^{20}$. It finds 15 atoms, 324 cliques, 308 distinct sums, 30 nonzero coefficients and eight labelled outputs falling into four isomorphism classes. It checks the common average, commutativity, simple spectrum, connectivity and rank.

The nine reference graphs from the [earlier census](output/census.txt) are separate input tests of the inverse. Across these visits the calculation returns 28 labelled outputs, each family agreeing with independent rational interpolation.

With `--sweep`, three finite boxes give 210, 216 and 249 distinct spaces respectively. For each space the lattice outputs agree with an independent method. The order-three box reaches all three labelled graphs. The first order-four box misses the three labelled cycles. The second reaches all 21 labelled graphs. The complete comparison set at each of these orders comes from a separate graph enumeration. No theorem takes the numerical output of these checks as an assumption.
