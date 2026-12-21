# A57 · What remains

[Main paper](pdf/Questions.pdf) · [Technical supplement](pdf/Boundary.pdf) · [Proof guide](../BOUNDARY.md) · [Previous submission](https://github.com/jpbruneton/open_quantum_problems/issues/161) · [Review](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777)

## The four questions from the review

| Question | What changed since #161 | What remains open |
| --- | --- | --- |
| Can a connected rank-two graph have three or more average states? | **Yes.** The [explicit graph](../A57/Questions.lean) has 131,072 vertices and four states of size 32,768. | Which smaller orders support four states? |
| Can an eigenvalue have degree at least three? | **Yes.** Every eigenvalue of the same graph is simple and quartic. The [supplement](pdf/Boundary.pdf#page=87) proves both degrees and state counts are unbounded. | Which intermediate state counts occur? |
| Is the four-cycle the only example with a repeated root? | **No.** [Regular examples](../Witness/Regular.lean) occur at every $2^k$ with $k\ge51$. [Theorem G](../A57/Gap.lean) excludes all further examples below 128. | The least further order lies in $[128,2^{51}]$. At 128 both state classes would have size 64. |
| Which orders work? | **Partial answer.** [Theorems 3 and 4](pdf/Questions.pdf#page=7) give explicit families and sufficient exponents. For each fixed odd part, [a finite set of exceptions](../A57/Questions.lean) determines every remaining answer. | A simple description of the exceptions across all odd parts is open. |

## The order question

Write $n=d\,2^k$ with $d$ positive and odd. The [census through 11](census.txt) finds precisely the orders 3, 4, 6 and 8. A [separate search at 12 and 13](../examples/jepa-orders.md) found no example. Both searches are computations outside Lean.

| Case | Result | Next step |
| --- | --- | --- |
| $d=1$ | Exactly $k\ge2$. | Complete. |
| $d=3$ | Orders 3 and 6 work, as does every $3\cdot2^k$ with $k\ge6$. | After the search at 12, the undecided orders are 24, 48 and 96. |
| Other odd parts | The sufficient exponent $7\lceil\log_2 d\rceil+17$ works uniformly. [Theorem J](../BOUNDARY.md#smaller-exponents) improves it for large $d$. | Find a practical rule for exponents below the bounds. |
| Odd orders | The only odd bipartite example is the three-vertex path by [Theorem F](pdf/Boundary.pdf#page=102). | Construct or exclude nonbipartite examples at odd orders above three. The first odd order beyond the searches is 15. |

[Theorem U](pdf/Boundary.pdf#page=66) proves that $U(n,2)$ counts the connected labelled examples. The test $U(n,2)>0$ is exact. Its large integers encode a sum over all binary edge choices. The result gives no practical algorithm for the remaining orders.

## Correction and verification

I withdraw the claim that the earlier occurrence coefficient alone classifies which bases occur. The new graph constructions avoid that test. The supplement also proposes a separate parametrization using two marked vertices. Its significance for the full classification requires independent assessment.

The [main replay](questions-verification.txt), [full replay](boundary-verification.txt), [import checks](boundary-imports.txt) and [examples](boundary-examples.txt) have separate records. See the [verification summary](boundary-updates.txt) for the scope of each check.

## Further results

| Question | Current result | What remains open |
| --- | --- | --- |
| What can rule out a candidate? | [Theorem P](pdf/Boundary.pdf#page=72) restricts the adjacency characteristic polynomial and walk vectors modulo two. At odd orders only $x^n$ and $x(x+1)^{n-1}$ are possible. | These necessary conditions still admit graphs of other ranks. |
| Can equality in the degree bound occur at odd order? | For $s\ge3$ [Theorem E](pdf/Boundary.pdf#page=76) excludes equality. Every state class must be even when one degree reaches $s$. | Does the strict degree bound alone admit further odd orders? |
| Can there be three states at odd order? | [Theorem T](pdf/Boundary.pdf#page=80) rules this out for every odd $n\ge11$ without a census. An example there would need at least four states, simple spectrum and trivial automorphism group. | Do any such odd orders work with four or more states? |
| What does the edge structure require? | At $n\ge4$ each vertex subset has at least as many neighbours as vertices. The graph has a spanning permutation along edges, hence a perfect matching if bipartite. See [Theorem F](pdf/Boundary.pdf#page=102) and [its proof](../A57/Parts.lean). | Further odd orders would need an odd cycle in a spanning union of edges and cycles. |
| How strong is the odd-order test? | [Theorem L](pdf/Boundary.pdf#page=106) forces divisibility by $2^{4(n-1)}$ in one of eight integer polynomials. It rules out all three graphs of simple spectrum passing P at orders five and seven. | It is a necessary condition. No new order is excluded by this comparison. |
| How many distinct orders work? | For every $\varepsilon>0$ and every sufficiently large fixed $r$, at least $X^{1-\varepsilon}$ orders up to $X$ have these $2^r$-state examples for all large $X$. | Positive density and a simple pattern of orders remain open. |
| How common are the four-state examples? | For every $\varepsilon>0$ and all sufficiently large $X$, at least $X^{2/3-\varepsilon}$ distinct orders up to $X$ work, even with four states and simple quartic spectrum. | This lower bound does not establish positive density. |
