# Four questions about rank-two average mixing

**Brett Kuprel** · [11-page paper](output/pdf/Questions.pdf) · [Lean statements](A57/Questions.lean) · [Technical supplement](output/pdf/Boundary.pdf) · [Proof guide](BOUNDARY.md) · [Open questions](output/remaining.md)

This is partial progress on [A57](https://openquantumproblems.com/p/A57) following [submission #161](https://github.com/jpbruneton/open_quantum_problems/issues/161). For a finite connected simple undirected graph, an average state is a row of the continuous-time average mixing matrix. We ask which graphs have average mixing rank two.

| Question from the [review of #161](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777) | Answer | Proof |
| --- | --- | --- |
| Can there be three or more average states? | **Yes.** A graph on 131,072 vertices has four states, each shared by 32,768 vertices. | [p. 3](output/pdf/Questions.pdf#page=3) · [Lean](Witness/Conclusion.lean) |
| Can an adjacency eigenvalue have degree at least three over the rationals? | **Yes.** All eigenvalues of the same graph are simple and quartic. | [p. 3](output/pdf/Questions.pdf#page=3) · [Lean](Witness/Block.lean) |
| Is the four-cycle the only example with a repeated eigenvalue? | **No.** There are regular examples at every $2^k$ with $k\ge51$. Each has at least $3\cdot 2^{\lfloor k/2\rfloor}$ distinct double roots. | [pp. 4–6](output/pdf/Questions.pdf#page=4) · [Lean](Witness/Regular.lean) |
| Which orders work? | **Partly settled.** Every fixed odd part occurs with all sufficiently large powers of two. The table below gives explicit bounds. | [pp. 7–10](output/pdf/Questions.pdf#page=7) · [Lean](A57/Questions.lean) |

## Orders

Write $n=d\,2^k$ with $d$ positive and odd. Here $k$ is a nonnegative integer.

| Odd part $d$ | Exponents proved to work | Scope |
| --- | --- | --- |
| $1$ | $k\ge2$ | [Exact](A57/Powers.lean). Orders 1 and 2 have rank one. |
| $3$ | $k=0,1$ and every $k\ge6$ | The [construction](A57/Twelve.lean) starts at 192. Orders 3 and 6 occur in the [census](output/census.txt). |
| Any positive odd $d$ | $k\ge7\lceil\log_2d\rceil+17$ | [Four states and simple quartic spectrum](Witness/Infinite.lean). The [supplement](output/pdf/Boundary.pdf#page=49) improves this bound for large $d$. |

For each $d$ only finitely many exponents remain below the sufficient bound. [Theorem U](output/pdf/Boundary.pdf#page=66) gives an exact count $U(n,2)$ of connected labelled examples. Its integers encode a sum over binary edge choices. A simple pattern for all orders and a practical test for the remaining cases are open.

A [separate computer search](examples/jepa-orders.md) found no example at 12 or 13. The search is outside the Lean proof. For odd part three, this leaves 24, 48 and 96 undecided.

## Check the results

The first command needs only Python 3.11 or newer. It reads the five input integers from [the Lean source](Witness/Example.lean), computes their Walsh transforms and checks all 32,768 quartics.

```sh
python3 -I examples/jepa-witness.py
```

With Elan and Git, build the [short Lean entry point](A57/Questions.lean) using the pinned [Lean 4.33.0](lean-toolchain) and [Mathlib](lake-manifest.json).

```sh
lake exe cache get
./verify-questions.sh
```

The [short check](output/questions-verification.txt) verifies the same five masks as page 3, builds the 154 local modules needed for the paper’s main theorems and replays their proofs in an empty Lean kernel. The two order families on pages 7–8 share [one induction](A57/TwoLayer/Grow.lean) and [one proof of the spectral and walk properties](A57/TwoLayer/Actual.lean).

For the supplementary results and earlier work, run the full checks below. The examples need uv and a C++17 compiler with 128-bit integers.

```sh
./verify.sh
python3 -I check_imports.py
./verify-boundary.sh
```

[Verification summary](output/boundary-updates.txt) · [Full replay](output/boundary-verification.txt) · [Imports](output/boundary-imports.txt) · [Examples](output/boundary-examples.txt)

To rebuild the PDFs with Tectonic installed, run `uv run render_questions.py` and `uv run render_boundary.py`. Before regenerating any files, run `python3 package_boundary.py` to verify the checksums and build two archives. `output/A57-questions.zip` contains the paper and its main proof dependencies. `output/A57-boundary.zip` contains the full project.

## Correction and scope

The earlier coefficient $c(S)$ asks whether a given basis diagonalizes a loopless binary adjacency with distinct eigenvalues on overlapping columns. I withdraw the claim that this finite test by itself classifies the occurring bases. The earlier listing bound counts trials and gives no practical speed guarantee. The [dependency audit](DependencyAudit.lean) checks that the constructions above avoid this coefficient, the old listing bound and its sign-rigidity and four-block estimates.

The [supplement](output/pdf/Boundary.pdf) gives the longer arguments, an unbounded family of state counts and algebraic degrees, and a separate parametrization from two marked vertices. It awaits independent review. See the [original issue](https://github.com/jpbruneton/open_quantum_problems/issues/161), [previous manuscript](STRUCTURE-README.md) and [earlier results](EARLIER.md) for context.

The constructions build on earlier work by [Bowei Liu](https://doi.org/10.5281/zenodo.24995075) and [Jaime Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing).

**AI use.** Brett Kuprel directed the work. OpenAI Codex assisted with the literature search, mathematical arguments, Lean proofs, software, verification and writing.
