> Historical description of the December 19 submission. The interpretation of the occurrence coefficient as a structural classification was withdrawn after the [review of #161](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777). See the [current results and build instructions](README.md).

# The split bases of rank-two average mixing

**Brett Kuprel** · [Research manuscript](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf) · [Lean statements](A57/Structure.lean) · [Page-by-page proof index](STRUCTURE.md) · [Build log](output/structure-verification.txt)

Which connected finite simple graphs have a continuous-time average mixing matrix of rank two? This is a proposed solution to the remaining classification question in [A57](https://openquantumproblems.com/p/A57). The [review of issue 157](https://github.com/jpbruneton/open_quantum_problems/issues/157#issuecomment-7848262439) accepted the earlier parametrization and asked which bases actually occur. It also raised the cost of searching the integer tables. The present proofs address these questions separately. This revision awaits independent review.

## Which bases occur?

A **split** real orthonormal eigenbasis has disjoint column supports within each repeated eigenvalue. Every graph in the question admits one. Theorem A describes these bases in both directions, for all finite orders and all eigenvalue multiplicities.

1. **Test a given basis.** On [pages 2–7](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=2), check the shape of the squared rows and the presence of a column of one strict sign. In the lattice of integral, zero-diagonal multipliers, take nonzero vectors shortest in their parity classes, strictly up to sign, that also satisfy the mark condition. Form the coefficients indexed by mutually perpendicular sets of these vectors. A basis of the required shape occurs exactly when some coefficient is nonzero. [Page 3](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=3) distinguishes the four occurring points on a whole circle of bases diagonalizing the same four-cycle.
2. **Generate the bases.** [Pages 8–16](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=8) start with at most $2n$ scalars from finite alphabets, one level per label and one endpoint ratio per field. These determine all allowed vectors, up to the order of the real embeddings. Check the mass in each field before taking a subgroup. A self-perpendicular subgroup, orientation and labelling select the rows. Apply the coefficient test. The inverse recovers every occurring basis, with the prescribed ordering and signs.
3. **Read out the graphs.** The sums that separate all visible pairs give the entire family. Two equivalent parameter sets yield isomorphic graphs and the converse holds. [Page 17](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=17) also describes every orthonormal eigenbasis, allowing arbitrary rotations in tied eigenspaces. [Pages 18–20](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=18) give consequences for average states, automorphisms, square classes and rational factorization.

## Cost of listing from the order alone

Theorem B gives a second way to generate the families. [Pages 21–29](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=21) specify an executable rational search that uses neither a graph nor a basis as input. It bypasses the large scalar alphabet. For any fixed band count $K\ge245760$, some constant $c$ gives

$$
 W(n)^{245760}\le n^{cn}2^{122879n^2}\qquad(n\ge2).
$$

The charge $W$ includes failed extensions, all visits to candidate keys, all charts and repeated outputs. For each fixed natural $d$, even $W(n)n^{dn}$ is eventually smaller than the number of connected isomorphism classes. This compares the specified trials with a census visiting every connected class. The constants are impractical. The theorem gives no measured runtime, bit complexity of the Lean implementation or claim about other algorithms that skip classes.

## Formal statements

Use `import A57.Structure`. The starting point is the limit of the averaged squared complex norm of entries of the matrix exponential. [Convergence](A57/Walk.lean#L17) is proved for every graph.

| Check | Lean entry point |
| --- | --- |
| Seven conclusions, including the quotient by isomorphism and the distance-regular case | [`A57.catalogue`](A57/Structure.lean#L96) |
| The coefficient criterion, scalar construction, rational records and physical occurrence | [`A57.which_bases`](A57/Structure.lean#L53) |
| All orthonormal eigenbases | [`A57.arbitrary_basis`](A57/Structure.lean#L67) |
| Exact matrix outputs from the [finite scalar construction](A57/ScalarList.lean#L66) | [`A57.scalar_outputs`](A57/Structure.lean#L76) |
| Rational characteristic polynomial obstruction | [`A57.factors`](A57/Structure.lean#L85) |
| Exact outputs for any rational matrix and the bound for the same program | [`A57.rational_outputs`](A57/Structure.lean#L40) and [`A57.listing`](A57/Structure.lean#L145) |
| Full rank for primitive distance-regular graphs, with rank one at order two | [`A57.primitive_walk`](A57/Statement.lean#L149) |

## Standalone verification

This directory is the complete Lake project. All 29 `math.*` modules and 87 `A57` modules are included as source. The only direct package in [lakefile.toml](lakefile.toml) is [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). The [manifest](lake-manifest.json) pins it and its transitive packages to Git commits. The [toolchain](lean-toolchain) selects Lean 4.33.0. No parent checkout or other quantum project is needed.

From this directory, with Elan and Git available, run

```sh
lake exe cache get
./verify.sh
```

The final line should be `A57 verification passed.` For a separate check of every resolved import, run `python3 -I check_imports.py` after the build with Python 3.9 or newer. [The check](check_imports.py) asks Lean where it actually found each module and verifies the local source tree and pinned revisions. [Recorded result](output/imports.txt). Verify file hashes with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

- [verify.sh](verify.sh) clears inherited Lean paths, builds the project, compiles **both** statement files explicitly, checks 299 named axiom reports, scans and replays all 116 proof modules, and runs both demonstration programs.
- [Audit.lean](Audit.lean) prints the formal definitions, theorem statements and axiom dependencies. [DependencyAudit.lean](DependencyAudit.lean) checks every project theorem and compares each allowed axiom against a separate import of Lean’s `Init`. The three are **`propext`, `Classical.choice` and `Quot.sound`**.
- The [verification log](output/structure-verification.txt) covers 2,846 declarations including 2,009 theorems. All 56,918 declarations in the safe dependency closure replay in an initially empty kernel at trust level zero. The audit inspects seven compiler-generated recursion helpers separately and checks that no project theorem depends on partial or unsafe code.
- The audit also checks which inputs the constructions can depend on. It follows 156 theorem references and 293 supporting links across the [32-page source](Structure.tex), plus 59 references and 115 links for the [earlier papers](PAPER.md). These checks establish proof dependencies. The match between each mathematical assertion and its formal statement still calls for reading the definitions.

## Examples and earlier results

The [worked examples](EXAMPLES.md) describe the Lean execution and independent exact comparisons. The Python and C++ computations supply no assumptions to the Lean proofs. To rebuild the manuscript with Tectonic and uv, run `uv run render_structure.py`. The historical PDF is written to `tmp/pdfs/historical/`. The [earlier submissions](EARLIER.md) include the integer construction, the recognition criterion, the census and instructions for reproducing the earlier checks. The [older log](output/verification.txt) records the previous 34-module version.

[Coutinho and Guo, Section 4](https://doi.org/10.1515/spma-2024-0025) asked the original finiteness and distance-regular questions. [Bowei Liu](https://doi.org/10.5281/zenodo.24995075) and [Jaime Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing) gave infinite families. [Nistal’s earlier kernel formula](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md) is stronger than the primitive conclusion in Theorem C. Section 5 contains the related spectral identity. [Page 32](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Structure.pdf#page=32) gives references and scope.

**AI use.** Brett Kuprel directed the work. OpenAI Codex searched the literature, developed the arguments, wrote and ran the proofs and supporting calculations, and drafted the manuscript and documentation.
