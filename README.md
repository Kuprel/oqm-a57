# Recognizing rank-two average mixing in quantum walks

**Brett Kuprel** · [Four-page paper](output/pdf/A57.pdf) · [Lean theorem](A57.lean) · [Verification log](output/verification.txt) · [Exact graph checks](output/atlas.txt) · [Catalogue entry A57](https://openquantumproblems.com/p/A57)

**Scope.** This is a proposed answer to the rank-two classification question in A57. It characterizes all finite nonempty simple undirected graphs by a necessary and sufficient test using their characteristic polynomial and ordinary walk counts. It does not enumerate isomorphism classes. The equivalence has been checked in Lean 4. Its novelty and the interpretation as a classification await independent review.

## What information survives?

Start the continuous-time quantum walk at a single vertex and average the destination probabilities over time. Rank two means that the resulting probability vectors lie on a line and at least two are different. A line can contain many distinct points. The key step here is that a repeated eigenvalue forces exactly two distinct vectors when the rank is two.

The three-vertex path and the four-cycle illustrate the two branches. The endpoints of the path give the same averaged distribution. On the cycle all vertices have the same number of closed walks of every length, yet opposite vertices form two different pairs. Thus closed walks alone would miss the cycle.

## The theorem checked in Lean

Let $A$ be the adjacency matrix of an $n$-vertex graph. Use the first $n$ matrices $I,A,\ldots,A^{n-1}$. Write $e_u$ for the coordinate vector at vertex $u$. The average mixing matrix $\widehat M=\sum_\theta E_\theta\circ E_\theta$, summed over the distinct spectral projectors, has rank two if and only if the applicable condition holds.

- **Distinct eigenvalues.** The vectors $r_u=((A^k)_{uu})_{k=0}^{n-1}$ lie on one affine line and at least two are distinct.
- **A repeated eigenvalue.** There are exactly two equivalence classes for the following relation. Two vertices $u,v$ are related when there are real coefficients $c_k$ such that $F=\sum_{k=0}^{n-1}c_kA^k$ sends $e_u$ to $e_v$ and $e_v$ to $e_u$. This means finding one set of coefficients for both directions, separately for each pair.

The second relation is strong cospectrality. In a spectral block the swap acts by a sign on the two projected vectors if they are nonzero. Conversely, interpolate the chosen signs on the distinct eigenvalues with a polynomial of degree below $n$. This gives the required swap. For integer adjacency matrices all consistency tests can be done over the rationals.

The proof of the repeated branch is short. On a two-dimensional plane in a repeated eigenspace, choose projected vectors $x,y$ which are linearly independent. If the average states lie on a line then each compressed state is $(1-t)xx^T+t yy^T$. Its determinant is $t(1-t)\det[x,y]^2$. The compression has rank at most one, so $t$ can be only zero or one. Conversely two distinct tuples of total trace one span a two-dimensional space. The paper develops the details.

| Declaration in [A57.lean](A57.lean) | Role |
| --- | --- |
| `modes` and `Modes.mixing` | Use Mathlib's orthogonal diagonalization of a real symmetric matrix and sum the squared entries of the full projectors. |
| `Modes.gram` and `Modes.mixing_line` | Turn rank two into a line of normalized outer-product tuples. |
| `Modes.repeated_iff` and `Modes.swap_iff` | Prove the two-value argument, both directions of the simultaneous swap and the finite interpolation bound. |
| `Modes.simple_iff` | Use the invertible Vandermonde matrix to transfer affine relations to return counts. |
| `symmetric_classification` and `rank_two` | Establish both directions for arbitrary nonempty finite real symmetric matrices and specialize to simple graphs. |
| `count_walks` | Identify entries of adjacency powers with counts of walks. |

Lean starts from the catalogue's projector formula for average mixing. The Cesàro integral, consequences for trees, degrees and higher multiplicities, the equivalent deletion test and the Python computation are outside Lean.

## Reproduce the proof

Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. With Elan available, run the following from this directory.

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds `A57`, prints the definitions and theorem statements via [Audit.lean](Audit.lean), checks all seven axiom reports against `[propext, Classical.choice, Quot.sound]` and replays the module using `leanchecker`. Run `uv run check.py` for the independent graph computations and `uv run render.py` with Tectonic installed to rebuild the [paper](A57.tex).

## Equivalent deletion test and its proof

Let $G$ be a finite connected simple undirected graph with adjacency matrix $A$. Write $p$ for its characteristic polynomial, $p_u$ for the characteristic polynomial after deleting vertex $u$, and $p_{uv}$ for the one after deleting both $u$ and $v$. Use the value 1 for the empty graph.

**Claim.** The average mixing matrix has rank two exactly in the following cases.

1. **All eigenvalues distinct.** The polynomials $p_u$ lie on a single affine line, and at least two differ. Equivalently, pick $a,b$ with $p_a \ne p_b$. Every $p_u-p_a$ must be a scalar multiple of $p_b-p_a$.
2. **Some eigenvalue repeated.** The vertices split into exactly two classes under this test. Distinct vertices $u,v$ are in the same class if $p_u=p_v$ and the denominator of $p_{uv}/p$ in lowest terms is square-free.

In case 2, each class has even size. Every repeated eigenvalue is an integer of multiplicity two. Each such eigenspace has a basis of two vectors with disjoint supports, one per class, with equal numbers of $+1$ and $-1$ on their supports.

For a nonregular graph in case 1, the scalar above is forced to be $(d_u-d_a)/(d_b-d_a)$ when the anchors have different degrees. Indeed the coefficient of $t^{n-3}$ in $p_u$ is $d_u-|E(G)|$, by the two-vertex principal minors. Equivalently, every closed-walk count at a vertex must be affine in its degree. To see this, expand $p_u(t)/p(t)$ at infinity as $\sum_{k\ge0}(A^k)_{uu}t^{-k-1}$.

### Argument

For each distinct eigenvalue $\theta$, let $E_\theta$ be its real orthogonal projector and $e_u$ the coordinate vector at $u$. Form the tuple of real matrices

$$
B_u=\big((E_\theta e_u)(E_\theta e_u)^T\big)_\theta.
$$

In the sum of the Frobenius inner products, $\langle B_u,B_v\rangle=\sum_\theta (E_\theta)_{uv}^2=\widehat M_{uv}$. Thus the rank is the dimension of the span of the tuples. Their total traces all equal one, so their affine dimension is exactly one less than the rank. Rank two means that the tuples lie on a line and are not all equal.

**Simple spectrum.** Each block is $(E_\theta)_{uu}E_\theta$. The diagonal resolvent identity
$$
\frac{p_u(t)}{p(t)}=((tI-A)^{-1})_{uu}
=\sum_\theta\frac{(E_\theta)_{uu}}{t-\theta}
$$
follows by cofactors and spectral decomposition. Taking residues recovers every coefficient of the tuple. Hence the polynomials and the tuples have the same affine dimension. This proves case 1.

**Repeated eigenvalue.** Suppose the rank is two. If there are three or more distinct tuples on the line, choose two endpoints and a third tuple strictly between them. In a repeated block the middle matrix is a strictly positive convex combination of two positive semidefinite matrices and has rank at most one. The range of this combination is the sum of their ranges, because its kernel is the intersection of their kernels. Thus both endpoints in this block have range in one common space of dimension at most one. This holds for every point on the line. Yet the sum of the blocks over all vertices equals $E_\theta$, of rank at least two. This contradiction forces exactly two distinct tuples. Conversely two distinct tuples of total trace one are linearly independent, giving rank two.

**Identifying the classes.** Equality of tuples is strong cospectrality, since the projected vectors must agree up to sign separately in each eigenspace. The deletion test is the criterion of [Godsil and Smith](https://arxiv.org/abs/1709.07975v1). To verify it, equality of $p_u$ and $p_v$ says precisely that the corresponding vectors have the same length in every block. By the complementary minor identity, the determinant of the two-by-two principal submatrix of $(tI-A)^{-1}$ at $u,v$ equals $p_{uv}/p$. The coefficient of $(t-\theta)^{-2}$ is the Gram determinant of $E_\theta e_u,E_\theta e_v$. No higher pole is possible. Thus the reduced denominator is square-free exactly when each pair is linearly dependent. Equal lengths then give equality up to sign, including zero vectors.

**Structure of the repeated blocks.** Let the two classes be $S,T$. In a repeated block the two outer products are $aa^T,bb^T$. Their weighted sum $|S|aa^T+|T|bb^T=E_\theta$ forces rank two and makes $\sqrt{|S|}a,\sqrt{|T|}b$ an orthonormal basis of its range. Consequently the entries of $a$ on $S$ are $\pm 1/|S|$, and those on $T$ vanish, by taking inner products with the projected coordinate vectors. The same holds for $b$ with the roles reversed. Scaling gives the stated sign vectors. Applying the integer matrix $A$ to either vector shows $\theta$ is integral. The positive Perron eigenvector is constant on each class by equality of the Perron blocks. Its orthogonality to both sign vectors forces the two sign counts to balance in each class.

## Independent finite check

Run `uv run check.py` here to compare the walk and deletion tests with a separate exact rank computation over the NetworkX graph atlas through seven vertices. The script uses integer matrices and rational polynomial arithmetic. It does not diagonalize numerically.

All three methods agreed on all 996 connected graphs. The six rank-two graphs have atlas identifiers G6, G14, G16, G17, G128 and G152. Only G16, the four-cycle, has a repeated eigenvalue. Its two classes are the pairs of opposite vertices.

For the independent computation let $m$ be the square-free part of $p$, and let $L,R$ act on matrices by left and right multiplication by $A$. Apply the polynomial $(m(s)-m(t))/(s-t)$ at $(L,R)$ to each $e_ue_u^T$. In spectral block $(\theta,\eta)$ its multiplier is zero for $\theta\ne\eta$ and $m'(\theta)\ne0$ for $\theta=\eta$. The resulting matrices therefore have the same span dimension as the tuples $B_u$. The check tests the argument on small graphs. The proof above applies to every finite order.

## AI-use statement

Brett Kuprel selected A57 from a shortlist prepared by OpenAI Codex and directed the submission. Codex searched the literature, developed the mathematical argument, wrote the Lean proof and exact checks, ran the verification and drafted the manuscript. Independent review is pending.

## Sources and prior results

- [Coutinho and Guo, Section 4](https://doi.org/10.1515/spma-2024-0025) asked whether the class is finite. The catalogue credits [Liu](https://doi.org/10.5281/zenodo.24995075) and [Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing) with infinite families. The recognition question here is the follow-up posed by [A57](https://openquantumproblems.com/p/A57).
- [Coutinho, Godsil, Guo and Zhan](https://arxiv.org/abs/1709.03591v1) study average mixing via the commutant. [Godsil and Smith](https://arxiv.org/abs/1709.07975v1), Lemma 5.4 and Corollary 8.4, relate strong cospectrality to equal average states and give the deletion test.
- [Godsil, Guo and Sinkovic](https://arxiv.org/abs/1709.07907v1), Corollary 5.2, already prove the rank formula using deletion coefficients in the simple-spectrum case. Their Theorem 5.7 concerns trees with simple spectrum. The repeated-eigenvalue implication is the key additional step in the recognition theorem.
- The separate primitive distance-regular question has a [proof claim by Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank). It is not part of this result.
