# A construction for rank-two average mixing

**Brett Kuprel** · [Main paper](output/pdf/Construction.pdf) · [Companion note](output/pdf/A57.pdf) · [Lean statements](A57/Statement.lean) · [Rational calculation](math/MixingRecipe.lean) · [Page-by-page proof index](PAPER.md) · [Verification log](output/verification.txt)

This is a proposed full solution of [Open Quantum Problems A57](https://openquantumproblems.com/p/A57). The [17 December 2026 review of #146](https://github.com/jpbruneton/open_quantum_problems/issues/146#issuecomment-7814379331) recorded the earlier walk-count criterion and a second proof of the primitive distance-regular result. It left A57 **Improved** and asked for a structural description of the connected rank-two graphs. The construction below is the new claim. Independent review of this revision is pending.

## What is classified

For every finite vertex set the [integer recipe](output/pdf/Construction.pdf#page=2) generates exactly the connected simple undirected graphs for which the time-averaged matrix of transition probabilities has rank two. There is no assumption on the order, spectrum, degrees or number of distinct average states. The construction is finite at each order and can be large.

The enumeration is empty at orders zero and one. For $n\geq 2$ the recipe has three steps.

1. Choose $n$ independent commuting symmetric matrices with integer entries from $-1$ through $n^{n-1}$. Use their real span. Require coverage of every vertex pair. The diagonal labels must lie on a line and take at least two values.
2. Choose two distinct loop labels and extend them to coordinates using $n-2$ pairs incident to the marks. Fixing the marked loops to zero makes all entries rational linear functions of these free bits.
3. Use the integer layers alone to prepare the [matrix pencil](output/pdf/Construction.pdf#page=6). Each set bit adds one fixed matrix. Require the sum to have independent columns and the edge scores to be binary. Draw precisely the pairs of score one.

The [finite calculation in Lean](output/pdf/Construction.pdf#page=11) checks raw data before accepting any word. The input contains digits, two vertices, the coordinate positions and a subset of the skew generators. It supplies no proof of validity. The program tests the chosen basis, solves the interpolation equations by Cramer’s rule and checks column independence with rational Gram determinants. It never takes a graph or computes a mixing rank.

Each labelled output determines one layer space by the [linear inverse](output/pdf/Construction.pdf#page=9). Each space generates at most $2^{n-2}$ labelled graphs with commuting adjacency matrices and the same full average mixing matrix. A vertex permutation identifies two codes exactly when it transports the space and matches the target free coordinates. Taking the quotient yields a bijection with isomorphism classes.

## Main theorem statements

| Result | Location |
| --- | --- |
| Both targets with the integral, squared norm, convergence and rank written together. The second starts from counts and connected distance graphs. | [`A57.enumeration_walk`](A57/Statement.lean#L141) and [`A57.primitive_walk`](A57/Statement.lean#L177) |
| The matrix exponential has the claimed Cesàro limit, retaining all equal-energy cross terms. | [`A57.continuous_time_limit`](A57/Statement.lean#L23) |
| The finite computation returns precisely the adjacency matrices of connected rank-two graphs, starting from the vertex set alone. | [`A57.exact_classification`](A57/Statement.lean#L94) and [`A57.exact_outputs`](A57/Statement.lean#L103) |
| The equivalent description uses rational comparisons or a matrix pencil. | [`A57.classification`](A57/Statement.lean#L30) and [`A57.pencil_classification`](A57/Statement.lean#L48) |
| The integer basis and two marked rows suffice. A single space has a common physical average. | [`A57.coordinates`](A57/Statement.lean#L39) and [`A57.same_family`](A57/Statement.lean#L65) |
| Each graph determines its space by linear equations. | [`A57.unique_layer_space`](A57/Construction.lean#L59) and [`A57.recover_layers`](A57/Construction.lean#L72) |
| Tables that share an output have the same space. Changing coordinates preserves the family, and each family has at most $2^{n-2}$ labelled outputs. | [`Layers.Table.Valid.common_space`](math/MixingPartition.lean#L45), [`Layers.Table.Valid.same_outputs`](math/MixingPartition.lean#L53), [`Layers.Table.Valid.eq_or_disjoint`](math/MixingPartition.lean#L59) and [`Layers.Table.Valid.size_bound`](math/MixingPartition.lean#L97) |
| Parameter equivalence and the bijection up to graph isomorphism. | [`A57.codes_iso`](A57/Statement.lean#L74) and [`A57.unlabelled_classification`](A57/Statement.lean#L80) |
| A second finite construction by signed patterns. | [`A57.connected_rank_two`](A57/Construction.lean#L26) |
| Primitive distance-regular graphs have full rank except at order two, where the rank is one. | [`A57.primitive_time_rank`](A57/Statement.lean#L85) and [`A57.primitive_rank`](A57/Distance.lean#L18) |
| The earlier criterion and the companion note’s multiplicity, parity, degree, leaf and tree results. | [`A57.rank_two`](A57.lean#L9) and [`A57/Consequences.lean`](A57/Consequences.lean) |

## Reproduce the Lean verification

This repository is a standalone Lake project. The [Lake configuration](lakefile.toml) declares Mathlib as its only direct package dependency. All 29 modules imported under `math.` are included in the `math/` directory alongside the five A57 proof modules. The [manifest](lake-manifest.json) pins every dependency to a Git revision. No parent checkout is required.

Check the files with `shasum -a 256 -c SHA256SUMS`. Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. Run the following commands in this directory with Elan and Git available.

```sh
lake exe cache get
./verify.sh
```

[verify.sh](verify.sh) builds the actual statement file, runs [Audit.lean](Audit.lean), replays every proof module using `leanchecker`, runs [DependencyAudit.lean](DependencyAudit.lean) and executes [the four-vertex example](Demo.lean). It checks all of the following.

- All 178 named axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The separate declaration scan covers every declaration in the 34 project proof modules, including private and generated helpers.
- The 59 theorem references and 115 proof dependencies marked in the two TeX sources resolve in the project. The [proof index](PAPER.md) describes the hypotheses and conclusions. Reading the prose against the formal statements is still a human review step.
- Code inputs, validity rules and comparison have no dependency on the graph type or mixing target. The matrix pencil itself needs no spectral frame. A separate dependency check on the [enumerator](math/MixingRecipe.lean#L121) also rules out the real numbers, the graph type and the abstract spaces used in the proof. The correctness proofs use the spectral theorem.
- The audit compares the three foundational axioms with a separate import of Lean’s `Init`. It replays the transitive closure of the safe declarations in an initially empty Lean kernel at trust level zero and compares the types and bodies. Two compiler-generated recursion helpers are inspected separately. No theorem depends on them.

The expected last line is `A57 verification passed.` The [captured log](output/verification.txt) reports 1,028 project declarations, 729 theorem declarations and 49,953 declarations replayed in the empty kernel. The mathematical proofs use classical choice. The [integer recipe](math/MixingRecipe.lean) is executable in Lean. The Python and C++ programs and their empirical results are separate checks.

## Reproduce the examples

Run `lake env lean --run Demo.lean` to check the empty outputs at orders zero and one, seven malformed inputs and all four words of the example, including the exact adjacency matrix. This is also the last test in `./verify.sh`. The [proof for this example](math/MixingFour.lean#L220) is independent of the execution check.

Run `uv run layers.py` with [four.json](four.json) as the default input. The only accepted word is `01`, giving the four-cycle. Supply another JSON list of $n$ symmetric integer $n$-by-$n$ matrices as the sole argument to try your own table.

Run `./verify-computations.sh` with uv and Clang or GCC supporting C++17, `__int128` and the bit-count builtins for the following exact checks. It compares the output with every listed record.

| Command | Recorded result |
| --- | --- |
| `uv run layers.py` | [Four words and their outcome](output/four.txt) by the [pencil](pencil.py). |
| `uv run check.py` | [996 connected graphs through order seven and 25 distance-regular graphs](output/atlas.txt). |
| `uv run census.py` | [Exact spectral rank](output/census.txt) for all 566 [stored candidates](output/candidates.g6). |
| `uv run generate.py` | [3,717 sign patterns, 160 accepted words and nine isomorphism classes](output/generation.txt). This is a small generation independent of the census. |
| `uv run compare.py` | [The two sets of nine classes coincide](output/comparison.txt). |
| `uv run layers.py --roundtrip` | [All nine labelled graphs recovered by the inverse](output/roundtrip.txt). The pencil, local power test and a separate factorization check agree on all 245 words of 12 tables, including three disconnected controls. |
| `uv run transport.py` | [56 codes on 18 tables](output/transport.txt). The parameter test agrees with graph isomorphism on 41,472,888 ordered triples of two same-order codes and a permutation. |
| `uv run crosscheck.py` | [Independent commutant ranks](output/crosscheck.txt) on 1,252 nonempty atlas graphs and all 566 census candidates, plus four nonisomorphic outputs from a single 16-vertex table. |

The fast check reruns the [screen](screen.cpp) on the stored candidates only. For the complete first stage, run `GENG=/path/to/geng ./reproduce-census.sh` using nauty 2.9.3. It streams one representative of each of 1,018,690,329 connected classes through order 11 and compares [counts](output/counts.txt) and retained graph6 strings. Finite checks are supplementary evidence. The proofs have no computational assumptions.

## Why the computational rank tests work

In the space of real symmetric matrices, the Frobenius orthogonal projection onto the matrices commuting with $A$ is $`X\mapsto\sum_\theta E_\theta X E_\theta`$, with one block per distinct eigenvalue. Applied to the diagonal units $`E_{uu}`$, the images have Gram matrix $\widehat M$ by page 4. This is the commutant viewpoint of [Coutinho, Godsil, Guo and Zhan](https://arxiv.org/abs/1709.03591v1).

* [The polynomial calculation](check.py) uses the square-free part $m$ of the characteristic polynomial. Apply $(m(s)-m(t))/(s-t)$ to each $`E_{uu}`$, with $s,t$ acting by left and right multiplication by $A$. This kills the off-diagonal blocks in an eigenbasis. It multiplies each remaining block by $m'(\theta)\ne0$, preserving the dimension of the span of the projected units.
* [The commutant calculation](crosscheck.py) solves $AB=BA$ for a symmetric matrix $B$ directly. On this solution space taking the diagonal is the adjoint of projecting diagonal matrices onto the space. The ranks agree. If $C$ is the constraint matrix with diagonal variables first and $C_0$ deletes those columns, the diagonal image has dimension $`\dim\ker C-\dim\ker C_0=n+\operatorname{rank}C_0-\operatorname{rank}C`$. The calculation uses exact integer matrices.
* The [initial screen](screen.cpp) only discards graphs whose closed-walk profiles have affine dimension greater than one. Indeed $\operatorname{diag}(A^k)$ is a diagonal of a commuting symmetric matrix, as is the all-ones vector from $I$. At rank two, subtracting the first vertex's profile leaves rank at most one. Constant profiles must also be retained, as the four-cycle illustrates.

### Four graphs from one table

The [additional example](crosscheck.py) builds one integer table on two copies of the eight binary triples. It tests four selected words. Two graphs have 52 edges but different triangle counts, 24 and 40. The other two have 44 and 60 edges. All four pass the pencil test. Computing the orthogonal projection directly with the Frobenius Gram matrix of a basis of the symmetric commutant gives the common average $(J+(673/2405)\sigma\sigma^T)/16$, where $J$ is all ones and $\sigma$ has eight entries $+1$ followed by eight $-1$. This is a computational illustration. The theorem and its proof use no particular table.

## Typesetting

To typeset the manuscripts, install Tectonic (tested with 0.17.0) and run `uv run render.py`. The sources are [Construction.tex](Construction.tex) and [A57.tex](A57.tex). Page footers name the first proof reference on the page.

## Priority and extent of the earlier review

The first branch of the criterion restates [Godsil, Guo and Sinkovic, Corollary 5.2](https://arxiv.org/pdf/1709.07907v1#page=11) using closed walks. The [17 December report](https://github.com/jpbruneton/open_quantum_problems/blob/d68c1bb267d008830a1a835ff752b54993f17d71/docs/reviews/2026-12-17-literature-update.md#issue-146-a57-a-second-proof-for-distance-regular-graphs-and-a-rank-two-test-kuprel) identifies the repeated-eigenvalue lemma as the new step. The even class sizes, the degree formula and the classification of rank-two trees on page 3 are paper results in the reviewed version.

[Jaime Nistal's note of 9 December](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md) has priority for the full-rank result and states a stronger kernel formula. Section 5 contains the spectral form of equation (2). Our proof derives the identity by counting edges across boundaries of balls.

The catalogue checked both proofs by hand and inspected the Lean sources at [`b4097af`](https://github.com/Kuprel/oqm-a57/tree/b4097afc161076627dab81bcf77303238e5efa63) without rebuilding them. It assigned no Lean badge. The [local audit](output/verification.txt) covers this revision.

## AI-use statement

Brett Kuprel selected A57 and directed this work. OpenAI Codex searched the literature and prior submissions, read the cited work including Jaime Nistal’s notes, developed the arguments, wrote and ran the Lean proofs and computational checks, and drafted and revised the manuscripts and this documentation.

## Sources and prior results

- [Coutinho and Guo, Section 4](https://doi.org/10.1515/spma-2024-0025) asked whether the class is finite. The catalogue credits [Liu](https://doi.org/10.5281/zenodo.24995075) and [Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing) with infinite families. The follow-up posed by [A57](https://openquantumproblems.com/p/A57) asks which connected graphs occur. The criterion decides membership for an individual graph.
- [Coutinho, Godsil, Guo and Zhan](https://arxiv.org/abs/1709.03591v1) study average mixing via the commutant. [Godsil and Smith](https://arxiv.org/abs/1709.07975v1), Lemma 5.4 and Corollary 8.4, relate strong cospectrality to equal average states and give the deletion test.
- [Godsil, Guo and Sinkovic](https://arxiv.org/abs/1709.07907v1), Corollary 5.2, already prove the rank formula using deletion coefficients in the simple-spectrum case. Their Theorem 5.7 concerns trees with simple spectrum. The repeated-eigenvalue implication is the key additional step in the recognition theorem.
- [Jaime Nistal](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md) earlier stated the stronger equality of kernels for all connected distance-regular graphs. The Lean proof here proves the direction needed for A57 and the full primitive result. It does not assume the earlier note or formalize the converse for arbitrary imprimitive graphs.
- [Breen et al., Proposition 3.1](https://arxiv.org/pdf/2007.09235#page=7) recover a Hadamard-diagonalizable Laplacian from the first row and fixed basis. See also [Johnston and Plosker](https://arxiv.org/abs/2308.15611) on restricted sign alphabets for Laplacians.
- McKay and Piperno, [Practical graph isomorphism, II](https://doi.org/10.1016/j.jsc.2013.09.003), for nauty and graph generation.
