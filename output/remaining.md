# A57 · What remains

[Paper](pdf/Questions.pdf) · [Contents](pdf/Questions.pdf#page=11) · [Proof guide](../BOUNDARY.md) · [Issue #180](https://github.com/jpbruneton/open_quantum_problems/issues/180) · [Original submission](https://github.com/jpbruneton/open_quantum_problems/issues/161) · [Review](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777)

For odd part five, the sufficient exponent has dropped from 38 to 7. The [two-state family](../A57/Twenty.lean) covers 31 additional exponents, starting at order 640. The four-state result still starts at 38 for this odd part.

## The four questions from the review

| Question | What changed since #161 | What remains open |
| --- | --- | --- |
| Can a connected rank-two graph have three or more average states? | **Yes.** The [explicit graph](../A57/Questions.lean) has 131,072 vertices and four states of size 32,768. | Which smaller orders support four states? |
| Can an eigenvalue have degree at least three? | **Yes.** Every eigenvalue of the same graph is simple and quartic. [Theorem D](pdf/Questions.pdf#page=98) proves both degrees and state counts are unbounded. | Which intermediate state counts occur? |
| Is the four-cycle the only example with a repeated root? | **No.** [Regular examples](../Witness/Regular.lean) occur at every $2^k$ with $k\ge51$. [Theorem G](../A57/Gap.lean) excludes all further examples below 128. | The least further order lies in $[128,2^{51}]$. At 128 both state classes would have size 64. |
| Which orders work? | **Partial answer.** [Theorems 3 and 4](pdf/Questions.pdf#page=7) give explicit families and sufficient exponents. For each fixed odd part, [a finite set of exceptions](../A57/Questions.lean) determines every remaining answer. | A simple description of the exceptions across all odd parts is open. |

## The order question

Write $n=d\cdot 2^k$ with $d$ positive and odd. The [census through 11](census.txt) finds precisely the orders 3, 4, 6 and 8. A [separate search at 12 and 13](../examples/jepa-orders.md) found no example. Both searches are computations outside Lean.

| Case | Result | Next step |
| --- | --- | --- |
| $d=1$ | Exactly $k\ge2$. | Complete. |
| $d=3$ | Orders 3 and 6 work, as does every $3\cdot2^k$ with $k\ge6$. | After the search at 12, the undecided orders are 24, 48 and 96. |
| $d=5$ | [Theorem X](pdf/Questions.pdf#page=130) covers every $5\cdot 2^k$ for $k\ge7$. The census excludes 5 and 10. | The undecided orders are 20, 40, 80, 160 and 320. |
| Other odd parts | The sufficient exponent $7\lceil\log_2 d\rceil+17$ works uniformly. [Theorem J](../BOUNDARY.md#smaller-exponents) improves it for large $d$. | Find a practical rule for exponents below the bounds. |
| Odd orders | The only odd bipartite example is the three-vertex path by [Theorem F](pdf/Questions.pdf#page=113). | Construct or exclude nonbipartite examples at odd orders above three. The first odd order beyond the searches is 15. |

[Theorem U](pdf/Questions.pdf#page=77) proves that $U(n,2)$ counts the connected labelled examples. The test $U(n,2)\gt 0$ is exact. Its large integers encode a sum over all binary edge choices. The result gives no practical algorithm for the remaining orders.

## What the new restrictions exclude

If there are $s$ states and every eigenvalue has degree $s$ over the rationals, [Theorem Y](pdf/Questions.pdf#page=132) forces all state classes to have the same size $m$, where $m=2$ or $4\mid m$. With four states and all roots quartic this requires $n=8$ or $16\mid n$.

With two states and no integer eigenvalue, [Theorem Z](pdf/Questions.pdf#page=133) gives equal classes and requires $n=4$, $n=8$ or $16\mid n$. At order 24 the two-state case would therefore need an integer eigenvalue, and the four-state case would need a root of degree below four. These necessary conditions leave the order open.

[Theorem N](pdf/Questions.pdf#page=135) has no condition on the eigenvalues. For every prime $r\ge5$, a rank-two graph of order $4r$ has at least three states. At order 20 the Lean proof uses the equality case of Bessel's inequality on both classes. An example at order 20 would therefore need three or more states.

[Theorem K](pdf/Questions.pdf#page=136) also has no condition on the eigenvalues. From order 11 through 128, a rank-two graph with two states has two classes of the same size, a multiple of four. Its order is therefore divisible by eight. Every other order in this range needs three or more states, including 36, 60, 84, 100 and 108, which Theorem N does not cover. At orders 24, 40 and 48 a two-state example would have classes of 12, 20 and 24 vertices. The count of cheapest quadratics is checked in Lean's kernel. Neither theorem restricts graphs with three or more states.

## What the searches do not reach

The 640-vertex graph uses one common basis from the Hadamard matrix of order 20 and one signed column per displacement. That form cannot reach 320 or 96. At a fixed nonzero frequency at most one column is unused and at most six are used once, so 20 columns need at least $6+2\cdot13=32$ entries and 12 columns need 16. Three tables on three bits have only 24 entries, and three tables on two bits have 12.

At order 48, two equal classes without integer eigenvalues need Hadamard matrices of order 24. A computer search with one common basis for all three blocks found no example for the 426 matrices tested. They cover at least 55 of the 60 equivalence classes. Different bases on the two layers were not searched. Neither remark is part of the Lean proof.

## Correction and verification

I withdraw the claim that the earlier occurrence coefficient alone classifies which bases occur. The new graph constructions avoid that test. [Theorem A](pdf/Questions.pdf#page=12) proposes a separate parametrization using two marked vertices. Its significance for the full classification requires independent assessment.

The [main replay](questions-verification.txt), [full replay](boundary-verification.txt), [import checks](boundary-imports.txt) and [examples](boundary-examples.txt) have separate records. See the [verification summary](boundary-updates.txt) for the scope of each check.

## Further results

| Question | Current result | What remains open |
| --- | --- | --- |
| What can rule out a candidate? | [Theorem P](pdf/Questions.pdf#page=83) restricts the adjacency characteristic polynomial and walk vectors modulo two. At odd orders only $x^n$ and $x(x+1)^{n-1}$ are possible. | These necessary conditions still admit graphs of other ranks. |
| Can equality in the degree bound occur at odd order? | For $s\ge3$ [Theorem E](pdf/Questions.pdf#page=87) excludes equality. Every state class must be even when one degree reaches $s$. | Does the strict degree bound alone admit further odd orders? |
| Can there be three states at odd order? | [Theorem T](pdf/Questions.pdf#page=91) rules this out for every odd $n\ge11$ without a census. An example there would need at least four states, simple spectrum and trivial automorphism group. | Do any such odd orders work with four or more states? |
| What does the edge structure require? | At $n\ge4$ each vertex subset has at least as many neighbours as vertices. The graph has a spanning permutation along edges, hence a perfect matching if bipartite. See [Theorem F](pdf/Questions.pdf#page=113) and [its proof](../A57/Parts.lean). | Further odd orders would need an odd cycle in a spanning union of edges and cycles. |
| How strong is the odd-order test? | [Theorem L](pdf/Questions.pdf#page=117) forces divisibility by $2^{4(n-1)}$ in one of eight integer polynomials. It rules out all three graphs of simple spectrum passing P at orders five and seven. | It is a necessary condition. No new order is excluded by this comparison. |
| How many distinct orders work? | For every $\varepsilon\gt 0$ and every sufficiently large fixed $r$, at least $X^{1-\varepsilon}$ orders up to $X$ have these $2^r$-state examples for all large $X$. | Positive density and a simple pattern of orders remain open. |
| How common are the four-state examples? | For every $\varepsilon\gt 0$ and all sufficiently large $X$, at least $X^{2/3-\varepsilon}$ distinct orders up to $X$ work, even with four states and simple quartic spectrum. | This lower bound does not establish positive density. |
