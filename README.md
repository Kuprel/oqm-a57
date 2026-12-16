# Rank two and full rank in quantum walks

**Brett Kuprel** · [Six-page paper](output/pdf/A57.pdf) · [Lean audit](output/verification.txt) · [Exact checks](output/atlas.txt) · [Open Quantum Problems A57](https://openquantumproblems.com/p/A57)

This project gives proofs for both stated targets of A57. Both main theorems have passed local Lean 4 kernel replay. Independent assessment of the claims and their novelty is pending.

| Question | Answer | Formal statement |
| --- | --- | --- |
| Which connected graphs have rank-two average mixing? | The characteristic polynomial and ordinary walk counts give an if-and-only-if test. The result also covers disconnected graphs. | [`A57.rank_two`](A57.lean#L508) |
| Does a primitive distance-regular graph have full rank? | Yes, with the sole exception of the two-vertex graph if it is called primitive. | [`A57.primitive_rank`](A57/Distance.lean#L592) |

The rank-two theorem characterizes membership in the class. It does not enumerate graphs up to isomorphism. The full-rank theorem was previously claimed in a stronger form by [Jaime Nistal, 9 December 2026](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md). The proof below uses centered indicators of balls. We make no priority claim for the full-rank conclusion.

## What information survives?

Start the continuous-time quantum walk at a single vertex and average the destination probabilities over time. Rank two means that the resulting probability vectors lie on a line and at least two are different. A line can contain many distinct points. The key step here is that a repeated eigenvalue forces exactly two distinct vectors when the rank is two.

The three-vertex path and the four-cycle illustrate the two branches. The endpoints of the path give the same averaged distribution. On the cycle all vertices have the same number of closed walks of every length, yet opposite vertices form two different pairs. Thus closed walks alone would miss the cycle.

## The rank-two theorem

Let $A$ be the adjacency matrix of an $n$-vertex graph. Use the first $n$ matrices $I,A,\ldots,A^{n-1}$. Write $e_u$ for the coordinate vector at vertex $u$. The average mixing matrix $\widehat M=\sum_\theta E_\theta\circ E_\theta$, summed over the distinct spectral projectors, has rank two if and only if the applicable condition holds.

- **Distinct eigenvalues.** The vectors $`r_u=((A^k)_{uu})_{k=0}^{n-1}`$ lie on one affine line and at least two are distinct.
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

## Full rank on primitive distance-regular graphs

For a connected graph of diameter $D$, write $A_r$ for the matrix indicating pairs at distance $r$, with $A_0=I$. The graph is **distance-regular** when the number of vertices simultaneously at distances $i,j$ from $x,y$ depends only on $i,j,d(x,y)$. It is **primitive** when every distance graph $A_r$ with $1\le r\le D$ is connected. These are the actual [Lean hypotheses](A57/Distance.lean#L145-L162). See [van Dam, Koolen and Tanaka, Eq. (5) and §2.9](https://arxiv.org/abs/1410.6294).

**Theorem.** In this convention the rank is $n$ for $n\ne 2$ and one for $n=2$. The exception is $K_2$, whose two projectors $(I\pm A)/2$ give $\widehat M=J/2$. The one-vertex graph has rank one.

### Why the last distance matters

Fix a center $x$. Let $s_r$ be the indicator vector of sphere $r$, let $k_r$ be its size and let $w_r$ count the edges from sphere $r$ to sphere $r+1$. For $r\lt D$, put

$$
m_r=\frac{1}{n}\sum_{i=0}^r k_i,\qquad
c_r=\sum_{i=0}^r s_i - m_r\mathbf 1,\qquad
K_x=\sum_{r=0}^{D-1}\frac{c_r c_r^T}{w_r}.
$$

The $k_r,w_r$ are independent of the center by distance-regularity. Write $J$ for the all-ones matrix. Each $w_r$ is positive by a shortest path of length $D$. Set $L=k_1I-A$ and $q_r=s_r/k_r$. Only the two boundary spheres contribute to $Lc_r$, giving $Lc_r=w_r(q_r-q_{r+1})$. Summing the differences with $c_{-1}=c_D=0$ yields

$$
LK_x=\sum_{r=0}^D q_r(c_r-c_{r-1})^T
=\sum_{r=0}^D\frac{s_r s_r^T}{k_r}-\frac{J}{n}.
$$

This is symmetric, so $K_x$ commutes with $A$. Form $H$ with $H_{xu}=K_x(u,u)$. Its entries depend only on distance. Squaring $c_r$ entrywise gives $(1-2m_r)c_r$ plus a constant vector. Therefore $L$ applied to the diagonal of $K_x$ gives $\sum_{r\lt D}(1-2m_r)(q_r-q_{r+1})=q_0+q_D-2\mathbf 1/n$. Since $H$ is symmetric, this proves

$$
LH=I+\frac{A_D}{k_D}-\frac{2J}{n}.
$$

If $\widehat M z=0$, the Gram representation gives $\sum_u z_u B_u=0$. Thus $z$ sums to zero and is orthogonal to the diagonal of any matrix commuting with $A$. To see this, let $K$ commute with $A$. Then $K=\sum_\theta E_\theta K E_\theta$. Multiply each block equation $\sum_u z_u B_u(\theta)=0$ by $K$, take traces and sum over $\theta$. Cyclicity of the trace gives $\sum_u z_u K(u,u)=0$. In particular $Hz=0$. The displayed identity forces $(k_D I+A_D)z=0$. Its quadratic form is half the sum of $(z_u+z_v)^2$ over ordered pairs at distance $D$. Every such pair has opposite values.

For $n\ge 3$, the graph joining pairs at distance $D$ is connected and has two distinct vertices with a common neighbor. Let $r$ be their distance in the original graph. By distance regularity, **every** pair at distance $r$ has a vertex at distance $D$ from both. Two sign changes give equal values on each such pair. The graph joining pairs at distance $r$ is connected, so $z$ is constant. Its zero sum forces $z=0$.

| Declaration in [A57/Distance.lean](A57/Distance.lean) | Role |
| --- | --- |
| `Modes.diagonal_zero` | Every row relation of the Gram factor annihilates the diagonal of every commuting matrix. |
| `Intersections.flux`, `Intersections.green_lap`, `Intersections.commutes` | Derive the boundary counts and prove the first matrix identity and commutation. |
| `Intersections.diagonal_lap`, `Intersections.alternates` | Prove the second identity and the sign change at maximum distance. |
| `no_alternation`, `primitive_full_rank`, `order_two`, `primitive_rank` | Finish the connectivity argument and handle all orders. |

## Reproduce the proofs

Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. With Elan available, run the following from this directory.

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds `A57` and `A57.Distance`, prints the definitions and theorem statements via [Audit.lean](Audit.lean), checks all 15 axiom reports against `[propext, Classical.choice, Quot.sound]` and replays both modules using `leanchecker`. Run `uv run check.py` for the independent graph computations and `uv run render.py` with Tectonic installed to rebuild the [paper](A57.tex).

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

In the sum of the Frobenius inner products, $`\langle B_u,B_v\rangle=\sum_\theta (E_\theta)_{uv}^2=\widehat M_{uv}`$. Thus the rank is the dimension of the span of the tuples. Their total traces all equal one, so their affine dimension is exactly one less than the rank. Rank two means that the tuples lie on a line and are not all equal.

**Simple spectrum.** Each block is $`(E_\theta)_{uu}E_\theta`$. The diagonal resolvent identity

$$\frac{p_u(t)}{p(t)}=((tI-A)^{-1})_{uu}=\sum_\theta\frac{(E_\theta)_{uu}}{t-\theta}$$

follows by cofactors and spectral decomposition. Taking residues recovers every coefficient of the tuple. Hence the polynomials and the tuples have the same affine dimension. This proves case 1.

**Repeated eigenvalue.** Suppose the rank is two. If there are three or more distinct tuples on the line, choose two endpoints and a third tuple strictly between them. In a repeated block the middle matrix is a strictly positive convex combination of two positive semidefinite matrices and has rank at most one. The range of this combination is the sum of their ranges, because its kernel is the intersection of their kernels. Thus both endpoints in this block have range in one common space of dimension at most one. This holds for every point on the line. Yet the sum of the blocks over all vertices equals $E_\theta$, of rank at least two. This contradiction forces exactly two distinct tuples. Conversely two distinct tuples of total trace one are linearly independent, giving rank two.

**Identifying the classes.** Equality of tuples is strong cospectrality, since the projected vectors must agree up to sign separately in each eigenspace. The deletion test is the criterion of [Godsil and Smith](https://arxiv.org/abs/1709.07975v1). To verify it, equality of $p_u$ and $p_v$ says precisely that the corresponding vectors have the same length in every block. By the complementary minor identity, the determinant of the two-by-two principal submatrix of $(tI-A)^{-1}$ at $u,v$ equals $p_{uv}/p$. The coefficient of $(t-\theta)^{-2}$ is the Gram determinant of $E_\theta e_u,E_\theta e_v$. No higher pole is possible. Thus the reduced denominator is square-free exactly when each pair is linearly dependent. Equal lengths then give equality up to sign, including zero vectors.

**Structure of the repeated blocks.** Let the two classes be $S,T$. In a repeated block the two outer products are $aa^T,bb^T$. Their weighted sum $|S|aa^T+|T|bb^T=E_\theta$ forces rank two and makes $\sqrt{|S|}a,\sqrt{|T|}b$ an orthonormal basis of its range. Consequently the entries of $a$ on $S$ are $\pm 1/|S|$, and those on $T$ vanish, by taking inner products with the projected coordinate vectors. The same holds for $b$ with the roles reversed. Scaling gives the stated sign vectors. Applying the integer matrix $A$ to either vector shows $\theta$ is integral. The positive Perron eigenvector is constant on each class by equality of the Perron blocks. Its orthogonality to both sign vectors forces the two sign counts to balance in each class.

## Independent finite check

Run `uv run check.py` here to compare the walk and deletion tests with a separate exact rank computation over the NetworkX graph atlas through seven vertices. The script uses integer matrices and rational polynomial arithmetic. It does not diagonalize numerically.

All three methods agreed on all 996 connected graphs. The six rank-two graphs have atlas identifiers G6, G14, G16, G17, G128 and G152. Only G16, the four-cycle, has a repeated eigenvalue. Its two classes are the pairs of opposite vertices.

For the independent computation let $m$ be the square-free part of $p$, and let $L,R$ act on matrices by left and right multiplication by $A$. Apply the polynomial $(m(s)-m(t))/(s-t)$ at $(L,R)$ to each $e_ue_u^T$. In spectral block $(\theta,\eta)$ its multiplier is zero for $\theta\ne\eta$ and $m'(\theta)\ne0$ for $\theta=\eta$. The resulting matrices therefore have the same span dimension as the tuples $B_u$. The check tests the argument on small graphs. The proof above applies to every finite order.

The same script checks both matrix identities over the rationals at every center of all 13 distance-regular graphs in the atlas and 12 further graphs through 35 vertices. All 14 primitive examples agree with the theorem, including the two-vertex exception. The computations also agree with Nistal’s stronger rank formula in all 25 examples.

## AI-use statement

Brett Kuprel selected A57 and directed this project. OpenAI Codex searched the literature, read Nistal’s earlier note, developed the arguments presented here, wrote the Lean formalizations and exact checks, ran the local verification and drafted the manuscript. Independent review is pending.

## Sources and prior results

- [Coutinho and Guo, Section 4](https://doi.org/10.1515/spma-2024-0025) asked whether the class is finite. The catalogue credits [Liu](https://doi.org/10.5281/zenodo.24995075) and [Nistal](https://github.com/n1stal/conjecture-lab/tree/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing) with infinite families. The recognition question here is the follow-up posed by [A57](https://openquantumproblems.com/p/A57).
- [Coutinho, Godsil, Guo and Zhan](https://arxiv.org/abs/1709.03591v1) study average mixing via the commutant. [Godsil and Smith](https://arxiv.org/abs/1709.07975v1), Lemma 5.4 and Corollary 8.4, relate strong cospectrality to equal average states and give the deletion test.
- [Godsil, Guo and Sinkovic](https://arxiv.org/abs/1709.07907v1), Corollary 5.2, already prove the rank formula using deletion coefficients in the simple-spectrum case. Their Theorem 5.7 concerns trees with simple spectrum. The repeated-eigenvalue implication is the key additional step in the recognition theorem.
- [Jaime Nistal](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md) previously claimed the stronger equality of kernels for all distance-regular graphs. The Lean proof here proves the direction needed for A57 and the full primitive result. It does not assume the earlier note or formalize the converse for arbitrary imprimitive graphs.
