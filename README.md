# Four questions about rank-two average mixing

**Brett Kuprel** · [Paper](output/pdf/Questions.pdf) · [Lean statements](A57/Questions.lean) · [Proof guide](BOUNDARY.md) · [Open questions](output/remaining.md) · [Submission #180](https://github.com/jpbruneton/open_quantum_problems/issues/180)

This is partial progress on [A57](https://openquantumproblems.com/p/A57) following the [review of #161](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777). For a finite connected simple undirected graph, an average state is a row of the continuous-time average mixing matrix. We ask which graphs have average mixing rank two.

The paper opens with the four results and their arguments on pages 1–10. The [guide on page 11](output/pdf/Questions.pdf#page=11) links to the detailed proofs, examples and references on pages 12–137.

| Question | Answer | Proof |
| --- | --- | --- |
| Can there be three or more average states? | **Yes.** A graph on 131,072 vertices has four states, each shared by 32,768 vertices. | [p. 3](output/pdf/Questions.pdf#page=3) · [Lean](Witness/Conclusion.lean) |
| Can an adjacency eigenvalue have degree at least three over the rationals? | **Yes.** All eigenvalues of the same graph are simple and quartic. | [p. 3](output/pdf/Questions.pdf#page=3) · [Lean](Witness/Block.lean) |
| Is the four-cycle the only example with a repeated eigenvalue? | **No.** There are regular examples at every $2^k$ with $k\ge51$. Each has at least $3\cdot 2^{\lfloor k/2\rfloor}$ distinct double roots. | [pp. 4–6](output/pdf/Questions.pdf#page=4) · [Lean](Witness/Regular.lean) |
| Which orders work? | **Partly settled.** Every fixed odd part occurs with all sufficiently large powers of two. The table below gives explicit bounds. | [pp. 7–10](output/pdf/Questions.pdf#page=7) · [Lean](A57/Questions.lean) |

## Stronger bounds on graph orders

For orders $5\cdot 2^k$, the [general construction](output/pdf/Questions.pdf#page=9) guarantees four states and simple quartic eigenvalues for $k\ge38$. The [two-state construction](output/pdf/Questions.pdf#page=130) gives two equally large state classes and simple quadratic eigenvalues for **every $k\ge7$**. This adds 31 exponents to the existence result. Direct graphs on 640 and 1,280 vertices give the first two orders. One starting table on 640 labels gives all subsequent doublings.

The [new restrictions](output/pdf/Questions.pdf#page=132) apply to specific spectra. With two states and no integer eigenvalue, $n=4$, $n=8$ or $16\mid n$. With four states and every eigenvalue quartic, $n=8$ or $16\mid n$. Both cases are impossible at order 24. The general order-24 question is open.

A [further restriction](output/pdf/Questions.pdf#page=135) needs no condition on the eigenvalues. For every prime $r\ge5$, a graph of order $4r$ with rank two has at least three states. The [Lean proof](A57/PrimeOrders.lean) bounds the number of irrational eigenvalues in terms of the greatest common divisor of the two class sizes. At order 20 it also uses the equality case of Bessel's inequality.

From order 11 through 128, a graph with rank two and two states has [two classes of the same size](output/pdf/Questions.pdf#page=136). The common size is a multiple of four, so $8\mid n$. Every order in this range not divisible by eight therefore needs at least three states. The [Lean proof](A57/Equal.lean) compares the cheapest distinct quadratic factors and the integer eigenvalues with the same energy bound. The kernel checks the [table of costs](A57/Equal/Table.lean).

## Orders

Write $n=d\cdot 2^k$ with $d$ positive and odd. Here $k$ is a nonnegative integer.

| Odd part $d$ | Exponents proved to work | Scope |
| --- | --- | --- |
| $1$ | $k\ge2$ | [Exact](A57/Powers.lean). Orders 1 and 2 have rank one. |
| $3$ | $k=0,1$ and every $k\ge6$ | The [construction](A57/Twelve.lean) starts at 192. Orders 3 and 6 occur in the [census](output/census.txt). |
| $5$ | $k\ge7$ | [Direct graphs at 640 and 1,280 and a proof for all doublings](A57/Twenty.lean). Orders 5 and 10 are absent from the [census](output/census.txt). |
| Any positive odd $d$ | $k\ge7\lceil\log_2d\rceil+17$ | [Four states and simple quartic spectrum](Witness/Infinite.lean). [Theorem J](output/pdf/Questions.pdf#page=60) improves this bound for large $d$. |

For each $d$ only finitely many exponents remain below the sufficient bound. [Theorem U](output/pdf/Questions.pdf#page=77) gives an exact count $U(n,2)$ of connected labelled examples. Its integers encode a sum over binary edge choices. A simple pattern for all orders and a practical test for the remaining cases are open.

A [separate computer search](examples/jepa-orders.md) found no example at 12 or 13. The search is outside the Lean proof. For odd part three, this leaves 24, 48 and 96 undecided. For odd part five, [five orders remain](output/remaining.md#the-order-question), from 20 through 320.

## Check the results

Both commands use only Python 3.11 or newer and its standard library. The first reads the [five input integers](Witness/Example.lean) and checks all 32,768 quartics. The second compares the tables for orders [640](A57/Twenty/Table04.lean) and [1,280](A57/Twenty/Table05.lean) with pages 8 and 131, checks all three ordered lists, traverses both graphs, verifies their degrees and checks the quadratic factors through order 81,920.

```sh
python3 -I examples/jepa-witness.py
python3 -I examples/jepa-twenty.py
```

With Elan and Git, build the [short Lean entry point](A57/Questions.lean) using the pinned [Lean 4.33.0](lean-toolchain) and [Mathlib](lake-manifest.json).

```sh
lake exe cache get
./verify-questions.sh
```

The [short check](output/questions-verification.txt) runs both scripts, builds the 162 local modules needed for the main theorems and replays their proofs in an empty Lean kernel. All three families on pages 7–8 share the [two-bit step](A57/TwoLayer/Grow.lean) and [proof of the spectral and walk properties](A57/TwoLayer/Actual.lean). The [one-bit step](A57/TwoLayer/Fold.lean) lets a [single starting table](A57/TwoLayer/Orders.lean) cover both parities of the exponent.

The full checks cover all 582 proof modules, including the order restrictions from [spectra](A57/Sixteen.lean), [class sizes](A57/PrimeOrders.lean) and [equal classes](A57/Equal.lean) and earlier work. [Paper.lean](examples/Paper.lean) restates the main claims using the time integral on page 1 and derives them from the public theorems. The examples need uv and a C++17 compiler with 128-bit integers.

```sh
./verify.sh
python3 -I check_imports.py
./verify-boundary.sh
```

The full script runs the two kernel checks in sequence by default. On a machine with enough memory for both, `A57_PARALLEL_REPLAY=1 ./verify.sh` runs them concurrently and requires both to pass.

[Verification summary](output/boundary-updates.txt) · [Full replay](output/boundary-verification.txt) · [Imports](output/boundary-imports.txt) · [Examples](output/boundary-examples.txt)

Run `python3 package_boundary.py` on the unmodified checkout to verify the checksums and build the source archives. Both contain the same paper and its TeX sources. `output/A57-questions.zip` has the 162 modules for the focused check. `output/A57-boundary.zip` has the full project.

With Tectonic installed, `uv run render_questions.py` builds [the complete paper](output/pdf/Questions.pdf) from [Questions.tex](Questions.tex), [Boundary.tex](Boundary.tex) and the included [proofs](examples).

## Correction and scope

The earlier coefficient $c(S)$ asks whether a given basis diagonalizes a loopless binary adjacency with distinct eigenvalues on overlapping columns. I withdraw the claim that this finite test by itself classifies the occurring bases. The earlier listing bound counts trials and gives no practical speed guarantee. The [dependency audit](DependencyAudit.lean) checks that the constructions above avoid this coefficient, the old listing bound and its sign-rigidity and four-block estimates.

[Theorem D](output/pdf/Questions.pdf#page=98) gives unbounded state counts and algebraic degrees. The [parametrization using two marked vertices](output/pdf/Questions.pdf#page=12) is a separate proposal that awaits independent review. See the [original issue](https://github.com/jpbruneton/open_quantum_problems/issues/161), [previous manuscript](STRUCTURE-README.md) and [earlier results](EARLIER.md) for context.

The constructions build on earlier work by [Bowei Liu](https://doi.org/10.5281/zenodo.24995075) and [Jaime Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing).

**AI use.** Brett Kuprel directed the work. Anthropic Claude developed the one-bit construction, the family with odd part five, Theorems N and K and the divisibility arguments, including Lean proofs. OpenAI Codex assisted with the literature search, mathematical arguments, Lean proofs and integration, software, verification and writing.
