# Proof guide and reproduction notes

[Paper](output/pdf/Questions.pdf) · [Main statements](A57/Questions.lean) · [Statement checks](examples/Paper.lean) · [Project overview](README.md)

## Overview

The four questions come from the [review](https://github.com/jpbruneton/open_quantum_problems/issues/161#issuecomment-7897698777) of [submission #161](https://github.com/jpbruneton/open_quantum_problems/issues/161). The paper gives mathematical arguments. The formal proofs live in the repository. For the main results, start with `import A57.Questions`. The nine theorems in the namespace `A57.Questions` are in [Questions](A57/Questions.lean) and [Growth](A57/Growth.lean).

| Pages | What to check | Lean statements and proofs |
| --- | --- | --- |
| [1–2](output/pdf/Questions.pdf#page=1) | The time average equals the sum of the squared projector entries. Ties retain all cross terms. | [`meanWalk_tendsto`](math/MixingAverage.lean) and [`walk_property`](A57/Walk.lean) identify the unique limit. [`Modes.gram`](math/SpectralMixing.lean) gives the rank test. |
| [3](output/pdf/Questions.pdf#page=3) | The same explicit graph answers the first two questions. It has four states of size 32,768, four specified degrees, rank two and simple quartic spectrum. | [`four_and_four`](A57/Questions.lean) uses the [five masks](Witness/Example.lean), [certificate](Witness/Certificate.lean) and [`Example.solution`](Witness/Conclusion.lean). [`four_state_witness`](Witness/Conclusion.lean) includes the time integral. |
| [4–6](output/pdf/Questions.pdf#page=4) | Regular examples with repeated eigenvalues exist at every binary exponent from 51. | [`beyond_cycle`](A57/Questions.lean) uses [`Double.powers`](Witness/Regular.lean). The definition `Regular` specifies two states and a set of distinct double roots of the stated size. |
| [7–8](output/pdf/Questions.pdf#page=7) | Every power of two from four works, as does every $3\cdot 2^k$ from 192 and every $5\cdot 2^k$ from 640. | [`binary`, `triple` and `quintuple`](A57/Questions.lean) give the orders. [`powers_of_two`](A57/Powers.lean), [`three_orders`](A57/Twelve.lean) and [`five_orders`](A57/Twenty.lean) give the spectra and states. [`from_table`](A57/Growth.lean) gives all exponents from a single seed. |
| [9](output/pdf/Questions.pdf#page=9) | For each odd part $d$, four states and simple quartic spectrum occur for $k\ge7\lceil\log_2d\rceil+17$. | [`Witness.all_orders`](Witness/Infinite.lean) proves the stronger conclusion. [`eventual`](A57/Questions.lean) combines the sufficient order bounds, including the smaller thresholds for $d=1,3,5$. |
| [10](output/pdf/Questions.pdf#page=10) | Below each cutoff, an exact integer test determines the finite set of exceptions. | [`count_test`](A57/Growth.lean) and [`orders`](A57/Questions.lean) use [`Sizes.positive`](A57/Sizes/Orders.lean). [`order_count` and `which_orders`](A57/Sizes.lean) include the actual walk. Computing the count is impractical at large orders. |
| [10](output/pdf/Questions.pdf#page=10) | The restrictions at two and four states each assume a specific spectrum. | [`full_degree_order` and `quartic_order`](A57/Sixteen/Degree.lean), [`quadratic_classes` and `quadratic_order`](A57/Sixteen.lean) are checked by the full build. |
| [10](output/pdf/Questions.pdf#page=10) | Two states are impossible at four times a prime from 20 onward, with no condition on the eigenvalues. | [`two_state_sizes` and `prime_order`](A57/PrimeOrders.lean) are checked by the full build. |
| [10](output/pdf/Questions.pdf#page=10) | From order 11 through 128 two states have equal classes, so the order is divisible by eight. | [`two_state_equal` and `eight_or_three`](A57/Equal.lean) are checked by the full build. |
| [10–11](output/pdf/Questions.pdf#page=10) | The guide links to additional bounds and a separate proposal using two marks. The earlier claim about the coefficient test is withdrawn. | [`Witness`](Witness.lean), [`Triple`](A57/Triple.lean), [`Parts`](A57/Parts.lean), [`Gap`](A57/Gap.lean), [`Spin`](A57/Spin.lean), [`Hankel`](A57/Hankel.lean) and [`Boundary`](A57/Boundary.lean) are checked by the full build. |

Run [`./verify-questions.sh`](verify-questions.sh) for the main results. The [focused audit](output/questions-verification.txt) checks 49 theorem references and 92 supporting links in the overview. It imports 162 project modules. The [full audit](output/boundary-verification.txt) covers 582 proof modules, checks thirteen additional references on pages 10 and 11, and brings the overview totals to 62 references and 113 supporting links. It also checks the proof references on pages 12–19 and 26–136. In total the audit checks 519 theorem references and 1,247 supporting links across 22 TeX files. The log gives page counts by source file.

[`examples/Paper.lean`](examples/Paper.lean) states the main claims using the time integral on page 1. It checks the four results, the cutoffs and the conclusions of Theorems D, G, K, N, T, X, Y and Z against Lean. The [dependency audit](DependencyAudit.lean) separately checks that each cited supporting theorem occurs in the proof of its target. The prose and the interpretation of the results still need human review.

## Detailed proofs

The page numbers below follow the [guide on page 11](output/pdf/Questions.pdf#page=11). Use `import Witness` for the whole project or `import A57.Hankel` for the construction from two marked vertices and the executable count. [`A57.walk_rank_iff`](A57/Walk.lean) relates the rank to the unique limiting matrix. See the [examples](output/boundary-examples.txt) for independent calculations.

### A concrete graph

In [`Witness/Conclusion.lean`](Witness/Conclusion.lean), `A57.four_state_witness` asserts existence on a specific finite type of cardinality 131,072. The limit has rank two and four distinct rows. The multiset of real characteristic roots has no repetitions. Every one of its members has minimal polynomial of degree four over the rationals. Symmetry ensures that these are all the adjacency eigenvalues.

| Step | Main source | What the proof checks |
| --- | --- | --- |
| Define a simple graph | [Graph](Witness/Graph.lean) | Two vertices are indexed by a 15-bit word each and one of four parts each. The bit at their XOR in a specified mask decides adjacency. The internal mask omits zero. |
| Supply the data | [Example](Witness/Example.lean) | `srca` through `srce` encode four cross connections and one common internal connection. Later numbers are proof hints. The theorem `verified` proves a nonzero result by kernel reduction. |
| Verify the transforms | [Words](Witness/Words.lean), [Fast](Witness/Fast.lean), [Packed](Witness/Packed.lean) | Character orthogonality, the exact recursive formula, bias and digit bounds, and agreement with the packed computation. |
| Verify all blocks | [Certificate](Witness/Certificate.lean) | `Masks.verify_sound` proves the five tests at every frequency and injectivity of the polynomial data. The theorem works for any tag function. |
| Exclude rational and quadratic factors | [Degree](Witness/Degree.lean), [Residues](Witness/Residues.lean), [Block](Witness/Block.lean) | Three nonsquares imply that the translated quartic is the minimal polynomial. Each block is simple and identical polynomials give identical data. |
| Compute the profiles | [Profiles](Witness/Profiles.lean), [Transform](Witness/Transform.lean) | The four block rows have parameters $0,1,3/4,1/4$. The orthogonal transform lifts all the modes with a common scaling of their squares. |
| Prove the result | [Conclusion](Witness/Conclusion.lean), [Questions](A57/Questions.lean) | The rank, distinct states, connectivity, characteristic roots, degrees of eigenvalues and vertex degrees all refer to the same graph. |

Each part contains 32,768 vertices. Within a part all average rows coincide. The lemma `Masks.Valid.states` proves the converse as well. No $131072\times131072$ matrix of floating-point values is formed.

The separate [generator](examples/witness.py) obtains the masks from [the C++ construction](examples/quartic.cpp) with `--masks`. The first character of each printed line corresponds to the zero word, the low bit in the encoded integer. By default the generator compares the full Lean source byte for byte. The flag `--write PATH` writes a separate candidate source. The kernel result uses only the supplied data and their proofs. The identification with the general family uses the generator and the written formulas.

### Symmetry at order eleven and above

[Theorem S](output/pdf/Questions.pdf#page=26) extends the free action in the [previous submission](A57/StateTheorems.lean) to **all** connected graphs of average rank two and order at least eleven. [Signs.lean](A57/Signs.lean) proves `free_symmetry`, `symmetry_order`, `two_state_order` and `repeated_order`. The last two imply that a graph of order at least eleven outside the multiples of four would need simple spectrum and at least three average states.

| Page | Step in the two-state case | Lean sources |
| --- | --- | --- |
| [26](output/pdf/Questions.pdf#page=26) | Signed row equations and a parity argument bound the number of integer roots using a sum of odd squares. At least four noninteger columns remain outside the positive mode. | [Rows](A57/Signs/Rows.lean), [Parity](A57/Signs/Parity.lean), [Energy](A57/Signs/Energy.lean), [Supply](A57/Signs/Supply.lean) |
| [27](output/pdf/Questions.pdf#page=27) | Extract two sign patterns balanced and mutually orthogonal on each class. Their four joint values occur equally often. | [Planes](A57/Signs/Planes.lean), [Partners](A57/Signs/Partners.lean), [Selection](A57/Signs/Selection.lean), [Patterns](A57/Signs/Patterns.lean) |
| [28](output/pdf/Questions.pdf#page=28) | An automorphism fixing one vertex would move a whole other class of size at least eight. Projecting $2A+I$ onto the negative modes bounds that size by four. | [Action](A57/Signs/Action.lean), [Movement](A57/Signs/Movement.lean), [Negative](A57/Signs/Negative.lean), [Projection](A57/Signs/Projection.lean), [LocalBound](A57/Signs/LocalBound.lean) |

### Every fixed odd part

For positive odd $d$, [`A57.four_state_orders`](Witness.lean) proves the same graph properties at every order $d\cdot 2^k$ with $k\ge 7\lceil\log_2d\rceil+17$. Its only assumptions are oddness and a numerical inequality. For example, it covers $3\cdot 2^k$ for $k\ge31$ and both $5\cdot 2^k$ and $7\cdot 2^k$ for $k\ge38$.

| Pages | What the proof checks | Selected Lean sources |
| --- | --- | --- |
| [29–31](output/pdf/Questions.pdf#page=29) | The two one-step starts cover both parities of the exponent. Four cross connections give the common direction and compatible radicands. | [Beginnings](Witness/Beginnings.lean), [Signals](Witness/Signals.lean), [Seed](Witness/Seed.lean), [Normalized](Witness/Normalized.lean) |
| [32–33](output/pdf/Questions.pdf#page=32) | At a possible exchange of the magnitudes the four-bit sign is unchanged even if the intervening pairs are skipped. | [Returns](Witness/Returns.lean), [Windows](Witness/Windows.lean), [Exchange](Witness/Exchange.lean), [Coordinates](Witness/Coordinates.lean) |
| [34–35](output/pdf/Questions.pdf#page=34) | The common internal set on fifteen bits is binary, avoids zero and resolves every frequency. This yields four states, rank two, connectedness, simple quartic spectrum and the limit at every power of two from $2^{17}$ onward. | [WalshPairs](Witness/WalshPairs.lean), [Correction](Witness/Correction.lean), [Inner](Witness/Inner.lean), [ShortCode](Witness/ShortCode.lean), [ShortBase](Witness/ShortBase.lean) |
| [38–39](output/pdf/Questions.pdf#page=38) | Skipped pairs supply the unused bits. A separate proof gives an alternative construction using eight parities at large odd exponents. | [Unused](Witness/Unused.lean), [Parities](Witness/Parities.lean), [Long](Witness/Long.lean), [Powers](Witness/Powers.lean) |
| [40](output/pdf/Questions.pdf#page=40) | New edges indexed by Hadamard columns move the scalar shifts. Spectral simplicity, connectedness, the quartic degrees and the four states survive. | [Displacements](Witness/Displacements.lean), [Change](Witness/Change.lean), [Multiplication](Witness/Multiplication.lean) |
| [41](output/pdf/Questions.pdf#page=41) | Disjoint displacement sets give distinct shifts divisible by 256. No additional edges coincide with the old ones. | [Tiles](Witness/Tiles.lean), [Placement](Witness/Placement.lean), [Orders](Witness/Orders.lean) |
| [42](output/pdf/Questions.pdf#page=42) | Extra bits can be added one at a time to the prefix. Two bounds on the same Hadamard size give a single exponent threshold. | [Doubling](Witness/Doubling.lean), [Infinite](Witness/Infinite.lean) |
| [43–45](output/pdf/Questions.pdf#page=43) | Complementary pairs on cyclic intervals and real anticommuting matrices supply the required Hadamard matrix for every odd part. | [Golay](Witness/Golay.lean), [Ten](Witness/Ten.lean), [Grouping](Witness/Grouping.lean), [Compact](Witness/Compact.lean), [Jordan](Witness/Jordan.lean), [Twist](Witness/Twist.lean), [Cyclic](Witness/Cyclic.lean), [Assembly](Witness/Assembly.lean) |

[`large.py`](examples/large.py), [`hadamard.py`](examples/hadamard.py) and [`cyclic.py`](examples/cyclic.py) check small instances, including the actual signs and row dot products. The proof in Lean covers the unbounded families independently of these tests.

### Smaller exponents

[Theorem J](output/pdf/Questions.pdf#page=60) uses three shorter words to encode the column. For positive odd $d$, put $g=\lceil\log_2 d\rceil$. [`A57.four_state_bound`](Witness.lean) proves that every $d\cdot 2^k$ at or above the indicated exponent works.

| Range | Sufficient exponent | Example |
| --- | --- | --- |
| $g\le15$ | $7g+17$ | $g=2$ gives 31 |
| $16\le g\le23$ | $144-g$ | $g=20$ gives 124 |
| $g\ge24$ | $3g+18+2\lceil2g/3\rceil$ | $g=30$ gives 148 |

[`A57.four_state_asymptotic`](Witness.lean) proves that for each $\varepsilon\gt 0$ and all sufficiently large $g$, $k\ge (5/3+\varepsilon)g$ suffices. Both statements include the unique time average, connectedness, rank, number of rows, simplicity and quartic degrees. The counting observation on page 67 follows from J. Theorem M proves a stronger bound in Lean.

| Pages | What the proof checks | Selected Lean sources |
| --- | --- | --- |
| [60–61](output/pdf/Questions.pdf#page=60) | Each nonzero address restricts the two signs to bent signs. The restricted Walsh magnitudes identify the first and second words. The unused points obey the same size bound. | [Presence](Witness/Presence.lean), [Fibers](Witness/Fibers.lean), [Allocation](Witness/Allocation.lean), [Capacity](Witness/Capacity.lean), [Packets](Witness/Packets.lean) |
| [62](output/pdf/Questions.pdf#page=62) | Four symmetric binary cross connections have the stated values. Taking out a common factor of two preserves the nonsquare tests. | [Bands](Witness/Bands.lean), [Selectors](Witness/Selectors.lean), [Crossings](Witness/Crossings.lean), [DoubleCross](Witness/DoubleCross.lean) |
| [63](output/pdf/Questions.pdf#page=63) | Reducing the two signals modulo a quarter of the Hadamard order recovers the frequency. The common shift supplies the third word. | [Channels](Witness/Channels.lean), [Adjusted](Witness/Adjusted.lean), [Registers](Witness/Registers.lean), [Combined](Witness/Combined.lean) |
| [64](output/pdf/Questions.pdf#page=64) | All five connections fit together. The resulting graph meets the target at the stated exponents. | [Inside](Witness/Inside.lean), [Panels](Witness/Panels.lean), [Layouts](Witness/Layouts.lean), [DenseOrders](Witness/DenseOrders.lean), [Shorter](Witness/Shorter.lean) |
| [65–66](output/pdf/Questions.pdf#page=65) | The length-ten pair multiplies an existing complementary pair. Powers of five cover the needed residues. A sparse expansion fills the interval. | [TenMix](Witness/TenMix.lean), [Lags](Witness/Lags.lean), [Products](Witness/Products.lean), [FivePowers](Witness/FivePowers.lean), [Chunks](Witness/Chunks.lean), [Sparse](Witness/Sparse.lean) |
| [67](output/pdf/Questions.pdf#page=67) | The auxiliary exponent is sublinear, giving the asymptotic assertion. | [Sublinear](Witness/Sublinear.lean) |

[`joint.py`](examples/joint.py) checks the binary edge action for matrices of orders 12 and 24. It compares all 12,288 signal frequencies in these two small tests, all choices of shift signs, aperiodic correlations at lengths up to 8,000, and the numerical bounds. The small tests exercise local identities. They do not meet the size hypotheses of J.

### Many distinct orders

[Theorem M](output/pdf/Questions.pdf#page=68) counts orders with a four-state graph and simple quartic spectrum. [`A57.four_state_count`](Witness.lean) supplies, for each $\varepsilon\gt 0$ and all sufficiently large $X$, a finite set of integers at most $X$ with at least $X^{2/3-\varepsilon}$ elements. Each element comes with the full graph conclusion. The proof gives a large explicit threshold. It does not determine the density of the successful orders.

[`Many.distinct`](Witness/Distinct.lean) gives the finite estimate. For $r\ge12$, $u\ge\max(64r(4r+1),8\cdot 2^{256r}+14)$, at least $2^{(32r-1)4ru}$ orders at most $2^{(6r+11)(32r+2)u+6}$ work. The choices of odd factors are independent. The ratio of the exponents approaches $2/3$.

| Pages | What the proof checks | Selected Lean sources |
| --- | --- | --- |
| [68–69](output/pdf/Questions.pdf#page=68) | The odd parts can be chosen independently at the required scales. The three lists of subsets have enough room. | [Axis](Witness/Axis.lean), [Spacing](Witness/Spacing.lean), [Room](Witness/Room.lean), [SizedOrder](Witness/SizedOrder.lean), [OddFactors](Witness/OddFactors.lean) |
| [70](output/pdf/Questions.pdf#page=70) | A normalized product basis diagonalizes the matrices supported on rows that agree outside a chosen set. The signs and binary entries are preserved. | [Grids](Witness/Grids.lean), [Corners](Witness/Corners.lean), [TensorAction](Witness/TensorAction.lean), [Mirrors](Witness/Mirrors.lean), [BinaryTiles](Witness/BinaryTiles.lean) |
| [71](output/pdf/Questions.pdf#page=71) | Successive divisibility and parity tests read the column indices. Padding keeps the magnitude bound for each individual word. | [Routes](Witness/Routes.lean), [Routing](Witness/Routing.lean), [Leading](Witness/Leading.lean), [Books](Witness/Books.lean) |
| [72](output/pdf/Questions.pdf#page=72) | Corrections at a nonconstant column are even. The two signed responses recover the remaining indices once the first list is known. | [Corrections](Witness/Corrections.lean), [Locations](Witness/Locations.lean), [Stencils](Witness/Stencils.lean), [Quarters](Witness/Quarters.lean), [StencilAction](Witness/StencilAction.lean), [LinearWalsh](Witness/LinearWalsh.lean), [Reading](Witness/Reading.lean) |
| [73](output/pdf/Questions.pdf#page=73) | The additional shift is divisible by 256, leaves the old internal edges untouched and distinguishes the entire first list. | [Traces](Witness/Traces.lean), [InternalShift](Witness/InternalShift.lean), [InternalBand](Witness/InternalBand.lean) |
| [74](output/pdf/Questions.pdf#page=74) | The two modified signals stay within the required size bounds and give the four binary cross connections. | [Totals](Witness/Totals.lean), [Margins](Witness/Margins.lean), [Combinations](Witness/Combinations.lean), [Links](Witness/Links.lean), [PairRoots](Witness/PairRoots.lean), [PairCross](Witness/PairCross.lean) |
| [74](output/pdf/Questions.pdf#page=74) | All labels and frequencies are distinguished. The order and the graph conclusion follow. | [Connection](Witness/Connection.lean), [Paths](Witness/Paths.lean), [AllLabels](Witness/AllLabels.lean), [PathLayout](Witness/PathLayout.lean) |
| [75–76](output/pdf/Questions.pdf#page=75) | A binomial coefficient gives enough odd primes. Distinct choices give distinct orders. Rounding covers every large cutoff. | [PrimeSets](Witness/PrimeSets.lean), [Independent](Witness/Independent.lean), [Distinct](Witness/Distinct.lean), [Exponents](Witness/Exponents.lean) |

[`many.py`](examples/many.py) checks all columns for 96 binary matrices of order 48, all 8,192 frequencies for each of two sample signs, 2,304 sampled strings and 15 large arithmetic parameter choices. The small tests check the local formulas. The Lean proof supplies the full construction and uniform estimates.

### No upper bound on states or degrees

[Theorem D](output/pdf/Questions.pdf#page=98) gives connected regular examples with exactly $s=2^r$ distinct rows and an eigenvalue of degree $s$ for **every integer $r\ge43$**. Every state class has size $n/s$. All adjacency roots are simple. The proof covers the actual time limit in [`Achieved`](A57/Spin/Actual.lean). The public [statements](A57/Spin.lean) are `A57.unbounded_states`, `A57.prescribed_states` and `A57.many_orders`.

- In the [spectral blocks](A57/Spin/Panels.lean), $r$ radical signs vary independently. This gives an [eigenvalue](A57/Spin/Energies.lean) of degree $s$. A [complex product](A57/Spin/Gauge.lean) gives $s$ different real coordinates, and the squared entries are affine in those coordinates in every block. [Rows.lean](A57/Spin/Rows.lean) proves the rank and row count.
- The [binary edges](A57/Spin/Wiring.lean) give integer spectra over the constant label column and radical spectra elsewhere. [Keys.lean](A57/Spin/Keys.lean) proves that no two eigenvalues coincide. [Signals.lean](A57/Spin/Signals.lean) constructs the sign matrices on the labels. Their responses identify a Walsh frequency and a tensor column [even after taking absolute values](A57/Spin/Readout.lean).
- [Growth.lean](A57/Spin/Growth.lean) supplies an explicit sufficient threshold `sufficient (r-1) (Nat.clog 2 d)` on the power of two for each odd part $d$. It is very large. For $r=43$ the number of marker bits already exceeds $2^{44}$.
- [Counting.lean](A57/Spin/Counting.lean) gets at least $2^{t(t+1)u}$ orders at most $2^{((t+40)(t+7)+1)u}$ for each fixed positive $t$ and $r\ge41+2t$ once $u$ is large. [Round.lean](A57/Spin/Round.lean) gives at least $X^{1-\varepsilon}$ distinct orders up to $X$ for each $\varepsilon\gt 0$ and every sufficiently large fixed $r$, for all sufficiently large $X$. This leaves the density open.

[`jepa-spin.py`](examples/jepa-spin.py) checks the block identities and distinct row parameters at three through ten directions, the Walsh formulas on small masks, and all column responses for the sign-matrix identity on 256 labels. Four smaller tests of the decoding use 16,384 frequency tuples in total. These separate tests use small parameters outside the size conditions on the complete graph.

### Double roots beyond the four-cycle

For every $d\ge51$, [`A57.repeated_orders`](Witness.lean) produces a connected regular graph of order $2^d$, a set of $3\cdot2^{\lfloor d/2\rfloor}$ distinct roots of multiplicity two, and the unique time average with rank two and exactly two states. The set gives a lower bound. Other blocks could also be scalar.

| Pages | What the proof checks | Selected Lean sources |
| --- | --- | --- |
| [46–47](output/pdf/Questions.pdf#page=46) | Split the vertex set into two copies and recover the paired words from signed integers. | [Cube](Witness/Cube.lean), [DigitPairs](Witness/DigitPairs.lean), [MarkedPairs](Witness/MarkedPairs.lean), [SignedSums](Witness/SignedSums.lean) |
| [48](output/pdf/Questions.pdf#page=48) | A signed trace records the paired digit sum. Pulses at the unit headers distinguish the integer blocks. | [Header](Witness/Header.lean), [Pulses](Witness/Pulses.lean), [TraceDigits](Witness/TraceDigits.lean), [Cylinders](Witness/Cylinders.lean) |
| [49–50](output/pdf/Questions.pdf#page=49) | The first nonzero bit selects exactly one group of terms. The zero word belongs to the last position. All the sign supports are disjoint. | [Regions](Witness/Regions.lean), [Primary](Witness/Primary.lean), [Secondary](Witness/Secondary.lean), [Slots](Witness/Slots.lean), [Partition](Witness/Partition.lean) |
| [51](output/pdf/Questions.pdf#page=51) | The valuation of the discriminant is odd. Its low bits and the trace recover each frequency in the quadratic case. | [Valuations](Witness/Valuations.lean), [ReadBack](Witness/ReadBack.lean), [Quadratics](Witness/Quadratics.lean) |
| [52](output/pdf/Questions.pdf#page=52) | Either integer root determines its block. The graph has a simple constant mode. All equal-energy terms in the time average are accounted for, including the scalar blocks. | [Isolation](Witness/Isolation.lean), [PairModes](Witness/PairModes.lean), [DoubleGraph](Witness/DoubleGraph.lean), [DoubleStates](Witness/DoubleStates.lean), [Doubles](Witness/Doubles.lean), [Regular](Witness/Regular.lean) |

[`repeated.py`](examples/repeated.py) chooses specific valid addresses. It checks individual Walsh identities and recovers frequencies from the characteristic data at exponents 51, 52, 99 and 188. These samples are separate from the Lean proof covering every exponent and frequency.

### The lower bound for a second example

[Theorem G](output/pdf/Questions.pdf#page=57) is proved in [Gap.lean](A57/Gap.lean). Under the assumptions of connectedness, rank two of the actual time average and a repeated adjacency eigenvalue, `A57.repeated_gap` concludes that the graph is isomorphic to the four-cycle or has at least 128 vertices. `A57.repeated_endpoint` shows that a graph at 128 would have two classes of size 64. Existence at this order remains open.

| Page | Deduction | Lean sources |
| --- | --- | --- |
| [57](output/pdf/Questions.pdf#page=57) | The other root of each quadratic is present. The class sizes determine a common factor of the cross products. Removing the positive mode or its plane leaves an explicit cost bound. | [Mates](A57/Gap/Mates.lean), [Supports](A57/Gap/Supports.lean), [Flow](A57/Gap/Flow.lean), [Ratio](A57/Gap/Ratio.lean), [Reserve](A57/Gap/Reserve.lean), [Kept](A57/Gap/Kept.lean) |
| [58](output/pdf/Questions.pdf#page=58) | Add the norm of the two diagonal blocks. Group integer modes by odd shift and quadratic planes by their larger root. Each positive discount is covered. | [Within](A57/Gap/Within.lean), [Compression](A57/Gap/Compression.lean), [Split](A57/Gap/Split.lean), [IntegerSum](A57/Gap/IntegerSum.lean), [Codes](A57/Gap/Codes.lean), [PlaneSum](A57/Gap/PlaneSum.lean) |
| [59](output/pdf/Questions.pdf#page=59) | The tables cover all positive discounts. Their margins exclude the displayed intervals. Two balanced pairs at order four force a cycle. | [Ranges](A57/Gap/Ranges.lean), [Discounts](A57/Gap/Discounts.lean), [Margins](A57/Gap/Margins.lean), [Lower](A57/Gap/Lower.lean), [Twins](A57/Gap/Twins.lean), [Cycle](A57/Gap/Cycle.lean) |

[The separate arithmetic check](examples/gap.py) enumerates both parities using trace and determinant, and tests every integer between the tabulated endpoints. The formal proof uses trace and discriminant, with kernel reduction for the table and inequalities proved on real intervals. Neither uses a graph census.

### An integer formula for the orders

[Theorem U](output/pdf/Questions.pdf#page=77) gives an integer $U(n,r)$ in the two natural number arguments. [`A57.order_count`](A57/Sizes.lean) identifies it with the count of connected labelled graphs on `Fin n` having a unique time average of rank $r$. [`A57.which_orders`](A57/Sizes.lean) specializes positivity to A57. It takes no marks or additional choices.

For $n\gt 0$ all ranks use the same six determinants of size $n^2$. The upper entries of one symmetric integer matrix are different powers of the same base. Reading a digit after multiplication by geometric sums recovers the sum over all binary assignments to those entries. The values are enormous. Page 82 gives written arithmetic and bit cost estimates. This argument gives no efficient method of deciding membership.

| Page | What the proof checks | Selected Lean sources |
| --- | --- | --- |
| [77–78](output/pdf/Questions.pdf#page=77) | `Sizes.number` sums a diagonal in a table of simultaneous ranks. Connectivity is a difference in the third coordinate. | [Orders](A57/Sizes/Orders.lean), [Differences](A57/Sizes/Differences.lean), [Counters](A57/Sizes/Counters.lean) |
| [79](output/pdf/Questions.pdf#page=79) | The first two ranks differ by the average rank even with repeated eigenvalues. An anchored incidence matrix has full column rank exactly for connected inputs. | [Gain](A57/Sizes/Gain.lean), [MixingRank](A57/Sizes/MixingRank.lean), [Anchored](A57/Sizes/Anchored.lean) |
| [80](output/pdf/Questions.pdf#page=80) | The nonnegative coefficients determine the three ranks. A uniform bound and an integer power isolate their joint zeros. | [Gram](A57/Sizes/Gram.lean), [Coefficients](A57/Sizes/Coefficients.lean), [Bounds](A57/Sizes/Bounds.lean), [Height](A57/Sizes/Height.lean), [Zeros](A57/Sizes/Zeros.lean) |
| [81](output/pdf/Questions.pdf#page=81) | Uniqueness of signed digits, the coefficient identity and an absolute bound justify rounding even with negative terms. | [Radix](A57/Sizes/Radix.lean), [Selection](A57/Sizes/Selection.lean), [Rounding](A57/Sizes/Rounding.lean), [Window](A57/Sizes/Window.lean) |
| [78–79](output/pdf/Questions.pdf#page=78) | The cell with first rank $n(n-1)$ counts just the simple spectra. For rank two this one cell suffices if $4\nmid n$ or if $n\lt 128$ and $n\ne4$. | [Ties](A57/Sizes/Ties.lean), [Simple](A57/Sizes/Simple.lean) |

[`sizes.py`](examples/sizes.py) checks the full scalar formula at order one, tighter constants at order two and 124 digit evaluations. It tests the three ranks against independent connectivity and minimal-polynomial calculations on all 1,252 nonempty atlas entries through order seven. Those tests use the actual graphs as inputs to the three matrices. The full large-integer formula for a whole order is justified by the Lean proof.

### Reduction modulo two

[Theorem P](output/pdf/Questions.pdf#page=83) bounds the number of distinct roots of the adjacency characteristic polynomial over an algebraic closure of $\mathbf F_2$ by the rank of the physical average. The [Lean statements](A57/Parity.lean) include the general rank bound and the polynomial and walk tests for connected graphs of rank two.

1. [Scale the columns](A57/Parity/Chart.lean) separately in a valuation ring with residue characteristic two. Each column has some coordinate equal to one. Every reduced column is a nonzero eigenvector. Orthogonality across different columns survives reduction, although the reduced columns can become proportional.
2. [Adjoin the walk vectors](A57/Parity/Walks.lean) $A^k\mathbf 1$. Their squares in characteristic two come from the diagonals of $A^{2k}$. A [rank comparison](A57/Parity/Model.lean) gives a common subspace of dimension at most the mixing rank. Distinct roots give independent eigenvectors.
3. [The four cases](A57/Parity/Cases.lean) use the zero trace and squaring of roots. When the order is odd the all-ones vector has nonzero norm in the residue field. With two roots at least one direction has nonzero norm, and the [unique column](A57/Parity/Odd.lean) in that direction has eigenvalue zero. Thus the characteristic polynomial is $x^n$ or $x(x+1)^{n-1}$.

[The independent check](examples/jepa-parity.py) evaluates the tests on 1,252 nonempty graph atlas entries and on the earlier census output. All nine known classes through order eleven pass. All four polynomial patterns occur among them. The tests also retain graphs of other ranks.

### A strict bound at odd order

[Theorem E](output/pdf/Questions.pdf#page=87) is stated in [Peak.lean](A57/Peak.lean). It applies to every connected rank-two graph with $s\ge3$ distinct average rows. It takes only **one** eigenvalue of degree $s$ to force all class sizes to be even.

- A representative amplitude from each class forms a [rational basis](A57/Peak/Basis.lean) at equality. The [rational projection](A57/Peak/Projection.lean) onto the conjugate columns has rank one on each class. Any [odd class](A57/Peak/Complement.lean) must then be a singleton.
- A singleton would force a common [profile of squares](A57/Peak/Profiles.lean) on all remaining columns. The sizes $m$ would be distinct, and each $m-1$ for $m\gt 1$ would [divide](A57/Peak/Divides.lean) the number of remaining columns.
- The [square-class identity](A57/Peak/Cluster.lean) groups the classes with $m\gt 1$ according to rational ratios of amplitudes. Each group has the same total weight for the weights $m-1$. A [gap between integer squares](A57/Peak/Spacing.lean) and [divisibility](A57/Peak/Exclude.lean) force each group to have a single member. Distinct sizes now leave at most two classes, a contradiction.

### At least four states at odd orders from eleven on

[Theorem T](output/pdf/Questions.pdf#page=91) combines the previous restrictions in [Triple.lean](A57/Triple.lean). The three-state exclusion includes order eleven and is independent of the small graph census.

- Under the three-state hypothesis, Theorem E gives [only integer roots and quadratic pairs](A57/Triple/Data.lean). Orthogonality and one class of odd size put all the quadratic pairs, apart from at most one, on a [common cut](A57/Triple/Cover.lean). A cut means that two eigenvectors of a pair agree on one class and are opposite off it, after choosing their signs.
- The centers of these pairs are integers of common parity. All [products](A57/Triple/Product.lean) of the radii are integers. Signed neighbor counts also give a [gap](A57/Triple/Gap.lean) between different radii. A [packing bound](A57/Triple/Grid.lean) gives a lower bound on the sum of $(2z+1)^2$ over the retained pairs.
- The [integer roots](A57/Triple/Single.lean) and any [exceptional pair](A57/Triple/Distance.lean) contribute further terms. The [final inequalities](A57/Triple/Margins.lean) contradict the trace bound after removing the positive eigenvector. The [independent check](examples/jepa-triple.py) includes the one-unit margin at order thirteen.

The next possible odd-order case would have at least four states. The theorem gives no construction there.

### A spanning permutation and the bipartite case

[Theorem F](output/pdf/Questions.pdf#page=113) applies to every connected rank-two graph of order at least four. The [formal statements](A57/Parts.lean) include the neighbour inequality for every vertex subset, the edge-supported permutation, the independent-set bound and the bipartite perfect matching. At odd order the only connected bipartite example is the path on three vertices. For every order from six onwards there is a noninteger eigenvalue.

| Page | Step | Lean sources |
| --- | --- | --- |
| [113](output/pdf/Questions.pdf#page=113) | Reduce a failed Hall condition to an independent set. Obtain the spanning permutation by Hall's theorem, and an actual perfect matching in the bipartite case. | [Scatter](A57/Parts/Scatter.lean), [Marriage](A57/Parts/Marriage.lean), [Matching](A57/Parts/Matching.lean), [Three](A57/Parts/Three.lean) |
| [114](output/pdf/Questions.pdf#page=114) | Extend a rectangular kernel vector. The split columns with the same eigenvalue have disjoint supports. A single zero column fixes the exterior state. | [Support](A57/Parts/Support.lean), [Rectangular](A57/Parts/Rectangular.lean), [Short](A57/Parts/Short.lean), [Nonintegral](A57/Parts/Nonintegral.lean) |
| [115](output/pdf/Questions.pdf#page=115) | Every outside vertex meets the independent set. Sum the Perron equations and intersect the line of squared entries with a parabola. | [Filled](A57/Parts/Filled.lean), [Parabola](A57/Parts/Parabola.lean), [Arcs](A57/Parts/Arcs.lean), [Account](A57/Parts/Account.lean) |
| [116](output/pdf/Questions.pdf#page=116) | If two degrees occur, integrality of the positive eigenvalue forces a contradiction. One degree gives three vertices with identical neighbourhoods. | [Excess](A57/Parts/Excess.lean), [Uniform](A57/Parts/Uniform.lean), [Complete](A57/Parts/Complete.lean), [Impossible](A57/Parts/Impossible.lean) |

[The comparison](examples/jepa-parts.py) checks all subsets and also computes a maximum matching in a bipartite graph on two copies. These agree on the 996 connected atlas entries through order seven and the 566 earlier candidates through order eleven. In the second group 505 pass the neighbour test. Eight of these have rank two. The only rank-two example failing the test is the three-vertex path. The two input collections overlap.

### Testing the integer coefficients at odd orders

[Theorem L](output/pdf/Questions.pdf#page=117) uses an odd order $n\ge5$. For $L_{d,b}f(X)=f(X+b\sqrt d)f(X-b\sqrt d)$ take all eight bit triples $a,b,c$. At least one $(L_{3,c} L_{2,b}\chi)(2X+a)$ must have every coefficient divisible by $2^{4(n-1)}$, where $\chi$ is the adjacency characteristic polynomial over the integers. See [the formal statement](A57/Lift.lean). As with P, the condition is necessary.

| Page | Step | Lean sources |
| --- | --- | --- |
| [117](output/pdf/Questions.pdf#page=117) | Work modulo $2R$ in a valuation ring of residue characteristic two. | [Place](A57/Parity/Place.lean), [Approx](A57/Lift/Approx.lean), [Chart](A57/Parity/Chart.lean) |
| [118](output/pdf/Questions.pdf#page=118) | Compare two linearly related profiles of squares and normalize a difference. | [Line](A57/Lift/Line.lean), [Contrast](A57/Lift/Contrast.lean), [Normalize](A57/Lift/Normalize.lean), [Relation](A57/Lift/Relation.lean) |
| [119](output/pdf/Questions.pdf#page=119) | All but one eigenvalue are congruent. Each column in the group has squared norm divisible by four after scaling to have a unit coordinate. | [Disjoint](A57/Lift/Disjoint.lean), [Cluster](A57/Lift/Cluster.lean), [Energy](A57/Lift/Energy.lean), [Norm](A57/Lift/Norm.lean) |
| [120](output/pdf/Questions.pdf#page=120) | Center an integer walk count and extract square roots modulo two. | [Axis](A57/Lift/Axis.lean), [Center](A57/Lift/Center.lean), [Cross](A57/Lift/Cross.lean), [Residue](A57/Lift/Residue.lean), [Digits](A57/Lift/Digits.lean), [Corner](A57/Lift/Corner.lean) |
| [121](output/pdf/Questions.pdf#page=121) | Expand the four signs and return to the integer coefficients. | [Content](A57/Lift/Content.lean), [Shift](A57/Lift/Shift.lean), [Product](A57/Lift/Product.lean), [Four](A57/Lift/Four.lean), [Pull](A57/Lift/Pull.lean) |

[The script](examples/jepa-lift.py) compares the coefficient recurrence with evaluations by Horner's method at more points than the degree. Among 874 connected atlas graphs of order five or seven, 49 pass P and 31 pass both P and L. All three simple-spectrum survivors of P fail L. Among the 235 earlier census candidates at odd orders from five through eleven, 67 pass P and 52 pass both. None of those 67 has simple spectrum. These collections overlap. The script also checks the three-vertex path outside the theorem's range and a synthetic polynomial for each of the eight centers.

### All powers of two

Theorems W, V and X share a single proof for two layers. [`Board`](A57/TwoLayer/Data.lean) specifies a common orthogonal basis and three connection matrices. [`Seed`](A57/TwoLayer/Data.lean) supplies the data for the one-bit and two-bit steps. The families differ in their initial tables and the spacing of the spectral data.

By [Theorem W](output/pdf/Questions.pdf#page=122), $U(2^k,2)\gt 0$ if and only if $k\ge2$. For an order $N=2^k$ in this range, a graph exists with two degree classes of equal size. These are exactly its average states. The degrees are $1,2$ at order four, then $N/2-2,N/2-1$. Every eigenvalue is simple and quadratic.

| Page | Step | Lean sources |
| --- | --- | --- |
| [122](output/pdf/Questions.pdf#page=122) | The graph and the order count, including invariance under a change of labels | [Powers](A57/Powers.lean), [Conclusion](A57/Powers/Conclusion.lean), [Relabel](A57/TwoLayer/Relabel.lean) |
| [123](output/pdf/Questions.pdf#page=123) | Walsh blocks, nonzero projections, two states, small tables | [Data](A57/TwoLayer/Data.lean), [Graph](A57/TwoLayer/Graph.lean), [Spectrum](A57/TwoLayer/Spectrum.lean), [Connected](A57/TwoLayer/Connected.lean), [States](A57/TwoLayer/States.lean), [Roots](A57/TwoLayer/Roots.lean), [Actual](A57/TwoLayer/Actual.lean), [Tables](A57/Powers/Tables.lean) |
| [124](output/pdf/Questions.pdf#page=124) | The two starts and induction | [Seeds](A57/Powers/Seeds.lean), [Grow](A57/TwoLayer/Grow.lean), [Signals](Witness/Signals.lean) |
| [125](output/pdf/Questions.pdf#page=125) | Last change and injectivity of the trace and discriminant | [Edges](A57/TwoLayer/Edges.lean), [Block](A57/TwoLayer/Block.lean), [Recover](A57/TwoLayer/Recover.lean), [Finish](A57/TwoLayer/Finish.lean) |

The two-bit step adapts [Nistal's sign recursion](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/rank-two-average-mixing/PROOF.md). See also [Liu's earlier family](https://doi.org/10.5281/zenodo.24995075). The [independent script](examples/jepa-powers.py) builds the three connection sets and checks the transform formulas, all block polynomials and both degrees from four through $2^{20}$ at powers of two. The Lean proof covers all exponents.

### The odd part three

[Theorem V](output/pdf/Questions.pdf#page=126) proves that every $3\cdot 2^k$ with $k\ge6$ works. At each of these orders there is an example with two equal state classes distinguished by degree, with all adjacency eigenvalues simple and quadratic. The threshold in H applies to a stronger requirement of four states and all roots quartic.

| Page | Step | Lean sources |
| --- | --- | --- |
| [126](output/pdf/Questions.pdf#page=126) | From two layers with a common orthogonal basis to the time average | [Data](A57/TwoLayer/Data.lean), [Graph](A57/TwoLayer/Graph.lean), [Modes](A57/TwoLayer/Modes.lean), [Spectrum](A57/TwoLayer/Spectrum.lean), [Connected](A57/TwoLayer/Connected.lean), [States](A57/TwoLayer/States.lean), [Roots](A57/TwoLayer/Roots.lean), [Actual](A57/TwoLayer/Actual.lean) |
| [127](output/pdf/Questions.pdf#page=127) | Individual signed matrices and direct graphs at orders 192 and 384 | [Mark](A57/Twelve/Mark.lean), [Read](A57/TwoLayer/Read.lean), [Code](A57/Twelve/Code.lean), [Lists](A57/Twelve/Lists.lean), [Table03](A57/Twelve/Table03.lean), [Table04](A57/Twelve/Table04.lean) |
| [128](output/pdf/Questions.pdf#page=128) | Two initial triples of integer responses and their two-bit extensions | [Table13](A57/Twelve/Table13.lean), [Table14](A57/Twelve/Table14.lean), [Bits](A57/TwoLayer/Bits.lean), [Grow](A57/TwoLayer/Grow.lean) |
| [129](output/pdf/Questions.pdf#page=129) | The signed gaps and the induction over exponents | [Recover](A57/TwoLayer/Recover.lean), [Edges](A57/TwoLayer/Edges.lean), [Finish](A57/TwoLayer/Finish.lean), [Series](A57/Twelve/Series.lean), [Initial](A57/Twelve/Initial.lean), [Twelve](A57/Twelve.lean) |

The [independent script](examples/jepa-twelve.py) compares the strings on pages 127 and 128 with the Lean lists, constructs the matrices from the individual signs and checks each transform against the actual action on the twelve columns. It also checks connectivity for both direct graphs and tests the recursion through $3\cdot2^{16}$.

### One starting table and the odd part five

[Theorem X](output/pdf/Questions.pdf#page=130) gives examples at $m2^j$ for every $j\ge2$ from one starting table on $m$ labels. The one-bit step supplies the first order $4m$ and the two-bit step supplies $8m$. Growing the table multiplies $m$ by four, so the same induction covers both parities. For $m=640$ this starts at 2,560. Changing one mask bit gives the direct graph on 1,280 vertices. Separate tables on 320 labels give the direct graph on 640 vertices. These graphs have two equally large state classes of distinct degrees and simple quadratic eigenvalues.

| Page | Step | Lean sources |
| --- | --- | --- |
| [130](output/pdf/Questions.pdf#page=130) | Recover the signed difference from the trace and discriminant, then distinguish all columns in the one-bit step | [Recover](A57/TwoLayer/Recover.lean), [Fold](A57/TwoLayer/Fold.lean), [Bits](A57/TwoLayer/Bits.lean), [Edges](A57/TwoLayer/Edges.lean) |
| [130](output/pdf/Questions.pdf#page=130) | The induction and its statement for graph orders | [Orders](A57/TwoLayer/Orders.lean), [Growth](A57/Growth.lean) |
| [131](output/pdf/Questions.pdf#page=131) | Paley matrix of order 20, the sorted keys, both direct graphs and all subsequent doublings | [Twenty matrix](Witness/Twenty.lean), [Path](A57/Twelve/Path.lean), [Table04](A57/Twenty/Table04.lean), [Table05](A57/Twenty/Table05.lean), [Twenty](A57/Twenty.lean) |

The [independent script](examples/jepa-twenty.py) reads the Lean data, compares the seven rows on pages 8 and 131, checks the three orderings, traverses both direct graphs and checks the stated degrees. It checks all quadratic factors at the first eight orders, from 640 to 81,920. The Lean proof covers every exponent.

### Restrictions on the order from the spectrum

[Theorem Y](output/pdf/Questions.pdf#page=132) assumes every eigenvalue has degree equal to the number of states. Each state class then has the same size $m$, with $m=2$ or $4\mid m$. For four states with all roots quartic this gives $n=8$ or $16\mid n$. [Theorem Z](output/pdf/Questions.pdf#page=133) treats two states with no integer eigenvalue and gives $n=4$, $n=8$ or $16\mid n$. These hypotheses matter. Neither result decides order 24 in general.

| Page | Step | Lean sources |
| --- | --- | --- |
| [132](output/pdf/Questions.pdf#page=132) | Count conjugate families, resolve the identity and compare three orthogonal sign rows | [Classes](A57/Sixteen/Classes.lean), [Rows](A57/Sixteen/Rows.lean), [Degree](A57/Sixteen/Degree.lean) |
| [133](output/pdf/Questions.pdf#page=133) | Split the conjugate pairs, prove equal class sizes and recover each internal matrix | [Frame](A57/Sixteen/Frame.lean), [Halves](A57/Sixteen/Halves.lean), [Blocks](A57/Sixteen/Blocks.lean) |
| [134](output/pdf/Questions.pdf#page=134) | Use the parity of triples and count the remaining quadratic factors | [Triple](A57/Sixteen/Triple.lean), [Count](A57/Sixteen/Count.lean), [Sixteen](A57/Sixteen.lean) |

### Two states at four times a prime

[Theorem N](output/pdf/Questions.pdf#page=135) assumes two states and $n\ge11$, with no condition on the eigenvalues. The class sizes $p,q$ are multiples of four. For $g=\gcd(p,q)$ there are at most $2+2\lfloor g^2/4\rfloor$ irrational eigenvalues, and the number $\ell$ of integer eigenvalues other than the largest satisfies $\ell(\ell^2-1)\le3n(n-1)$. At $n=4r$ with $r$ prime this forces $g=4$, which rules out every $r\ge7$. At order 20 both bounds are tight. Equality in Bessel's inequality then removes the cross coefficients of the integer columns, and at least seven integer energies of one parity exceed the energy bound.

| Page | Step | Lean sources |
| --- | --- | --- |
| [135](output/pdf/Questions.pdf#page=135) | Bessel's inequality for one row of cross edges, the count of irrational columns and the energy bound for the rest. At order 20, the equality case and the count of orthogonal sign vectors on each class | [PrimeOrders](A57/PrimeOrders.lean), [Flow](A57/Gap/Flow.lean), [Rows](A57/Signs/Rows.lean), [Parity](A57/Signs/Parity.lean) |

[`two_state_sizes`](A57/PrimeOrders.lean) states that some integer $\ell\ge0$ satisfies $n\le\ell+2+2\lfloor g^2/4\rfloor$ and $\ell(\ell^2-1)\le3n(n-1)$ for the sizes $p,q$ of the two state classes. The counts of eigenvalues are `irrational_few` and `integer_bound` in the same file. [`twenty_order`](A57/PrimeOrders.lean) proves the case of order 20, and [`prime_order`](A57/PrimeOrders.lean) combines it with every prime from seven.

### Two states up to order 128

[Theorem K](output/pdf/Questions.pdf#page=136) assumes two states and $11\le n\le128$, with no condition on the eigenvalues. The two classes then have the same size $n/2$, a multiple of four. Suppose instead the sizes are $p<q$. With a repeated eigenvalue Theorem G already excludes this. With simple spectrum write $u=pq/\gcd(p,q)^2$. Apart from the positive column and its partner there are $r\le p-1$ irrational planes and at least $n-2-2r$ integer eigenvalues. A plane costs $(2x+1)^2+(2y+1)^2+8uh^2$ with $h\ge1$, and distinct planes have distinct irreducible quadratics. The integer eigenvalues cost at least $\ell(\ell^2-1)/3$, or $\ell(4\ell^2-1)/3$ when $x\equiv y\pmod 2$. In every one of the 5,440 cases the total exceeds $n(n-1)$. The least possible cost of a plane settles all but 60 cases. For the others, on 17 pairs of class sizes, a table lists every irreducible quadratic below a threshold. The least margin is six.

| Page | Step | Lean sources |
| --- | --- | --- |
| [136](output/pdf/Questions.pdf#page=136) | Count the planes and the integer eigenvalues, bound the planes by the discounts below a threshold and compare with the energy bound in every case | [Equal](A57/Equal.lean), [Planes](A57/Equal/Planes.lean), [Table](A57/Equal/Table.lean), [Coverage](A57/Gap/Coverage.lean), [Split](A57/Gap/Split.lean) |

[`exact_rows` and `margins`](A57/Equal/Table.lean) are the two kernel computations. [`two_state_equal`](A57/Equal.lean) gives the class sizes and [`eight_or_three`](A57/Equal.lean) the consequence for the number of states.

### The order criterion and marked count

Here both marks are part of the object. They are ordered, and their states are the opposite ends of the segment of average rows. The three probes are the two marked coordinate vectors and the all-ones vector. A word consists of $2n$ symmetric matrices of order three. It gives the pairings of these probes against powers of the shift from zero through $2n-1$.

| Pages | Statement or step | Lean source |
| --- | --- | --- |
| [12–13](output/pdf/Questions.pdf#page=12) | `criterion` and `labelled_count` connect the order sum and one word's multiplicity to the physical problem. | [Boundary](A57/Boundary.lean), [Classification](A57/Boundary/Classification.lean) |
| [14](output/pdf/Questions.pdf#page=14) | Recover the extreme rows and split spectral coordinates, including the two orthogonal projected lines at a double eigenvalue. | [Endpoint](A57/Boundary/Endpoint.lean), [Recovery](A57/Boundary/Recovery.lean) |
| [15](output/pdf/Questions.pdf#page=15) | The word determines the spectral data up to the permitted coordinate choices. There are only finitely many realizations. | [Moments](A57/Boundary/Moments.lean), [Probes](A57/Boundary/Probes.lean), [Records](A57/Boundary/Records.lean) |
| [16](output/pdf/Questions.pdf#page=16) | The dual quotient, unit-vector pool, and family of compatible subgroups are finite. Integral stable extensions correspond to such subgroups. | [Residues](A57/Boundary/Residues.lean), [Shell](A57/Boundary/Shell.lean), [Gluing](A57/Boundary/Gluing.lean) |
| [17](output/pdf/Questions.pdf#page=17) | Reaching weight $n$ forces an orthonormal basis, and the two trace identities force a loopless binary matrix. The graph is connected and has rank two. | [Fill](A57/Boundary/Fill.lean), [Realization](A57/Boundary/Realization.lean) |
| [18](output/pdf/Questions.pdf#page=18) | Marked isomorphism and labelling. All graphs at one word arise, with exactly $n!$ labelled marked objects per marked class. | [Rigidity](A57/Boundary/Rigidity.lean), [Transfer](A57/Boundary/Transfer.lean), [Marked](A57/Boundary/Marked.lean) |
| [19](output/pdf/Questions.pdf#page=19) | Compatible sets of positive-weight residues have weight at most $n$. Those of weight $n$ correspond bijectively to the successful subgroups. | [Compatibility](A57/Boundary/Compatibility.lean), [Counting](A57/Boundary/Counting.lean) |

The coefficients in Theorem B are natural-number counts. A word with no spectral realization contributes zero. The Lean definition chooses spectral coordinates noncomputably and proves the count independent of that choice. The following result removes that choice from the calculation.

### An executable count

Theorem C in [Hankel.lean](A57/Hankel.lean) has two entry points. `A57.Hankel.labelled_count` proves that `evaluate w` multiplied by $n!$ counts the labelled pairs of an adjacency matrix and ordered endpoint marks at that exact word. `A57.Hankel.criterion` proves that `total n` is positive exactly when there is a connected graph on $n$ vertices whose continuous-time average has rank two. The program has no input eigenvalues or candidate graphs.

| Pages | Step | Lean sources |
| --- | --- | --- |
| [53](output/pdf/Questions.pdf#page=53) | At most $n+1$ splits suffice. Use the first with nonsingular Gram matrix. Solve for the shift and three probes. | [Prefixes](A57/Hankel/Prefixes.lean), [Layouts](A57/Hankel/Layouts.lean), [Pivots](A57/Hankel/Pivots.lean), [Moments](A57/Hankel/Moments.lean) |
| [54](output/pdf/Questions.pdf#page=54) | Project outer products away from the range of $Y\mapsto TY-YT^\top$. This retains exactly the state relations, including every tie. | [Projection](A57/Hankel/Projection.lean), [Commutators](A57/Hankel/Commutators.lean), [Congruence](A57/Hankel/Congruence.lean), [Profiles](A57/Hankel/Profiles.lean), [States](A57/Hankel/States.lean) |
| [55](output/pdf/Questions.pdf#page=55) | Test the word, enumerate vectors and count compatible supports of weight $n$. | [Rules](A57/Hankel/Rules.lean), [Positive](A57/Hankel/Positive.lean), [Fractions](A57/Hankel/Fractions.lean), [Weight](A57/Hankel/Weight.lean) |
| [56](output/pdf/Questions.pdf#page=56) | Construct all marked graphs, recover the chosen vectors uniquely and prove agreement at every word. | [Realization](A57/Hankel/Realization.lean), [Uniqueness](A57/Hankel/Uniqueness.lean), [Recovery](A57/Hankel/Recovery.lean), [Counting](A57/Hankel/Counting.lean), [Search](A57/Hankel/Search.lean) |

After `lake build Witness` run the executable examples with

```sh
lake env lean --run examples/Calc.lean
```

[Calc.lean](examples/Calc.lean) gives the moment formulas. The four-cycle with adjacent marks gives four eligible vectors in one residue and one marked class. Changing only the last total moment gives zero. A triangle has a nonsingular split but no accepted class. The zero word has no pivot at all.

The executable program is a reference implementation. Its rectangular enumeration of walk samples and the full alphabet of words can be very large. It uses a pivot lattice, tests two integral pairings on residues and proves equality of the final counts. The intermediate residue sets can differ from the ones in Theorem B. The faster number-field and prime-by-prime methods on pages 20–21 have written proofs.

### Removing the marks

The construction in [Unmarked](A57/Boundary/Unmarked.lean) takes a union of finite sets of integer tables. `unmarked_bijection` gives exactly one table per ordinary graph isomorphism class. The quotient on the graph side is by arbitrary graph isomorphism. No graph or prior enumeration is used on the table side. The dependency audit checks that separation.

For each ordered pair of shell vectors, take columns of walk counts from each for times zero through $n$. Use the pair only if the columns through time $n-1$ from the two vertices jointly span. The original pair works by [ShellTables](A57/Boundary/ShellTables.lean). Sort the rows and take the first table in any fixed total order. Lean uses an injection into the natural numbers, and [the Python implementation](boundary_tables.py) uses lexicographic order. Each convention gives a complete invariant. The representatives need not coincide between conventions.

[Reconstruction](A57/Boundary/Reconstruction.lean) proves the table determines the graph. [TableCopies](A57/Boundary/TableCopies.lean) proves that its multiplicity over all ordered pairs equals the automorphism group order. For the two order-16 outputs the orders are both eight. The following command prints the two tables and their multiplicities.

```sh
uv run boundary_tables.py examples/word16.json
```

For labelled graphs [Markings](A57/Boundary/Markings.lean) and [Factors](A57/Boundary/Factors.lean) recover the number $2m_0m_1$ of ordered endpoint pairs from the sizes of the two extreme classes. [Forgetting](A57/Boundary/Forgetting.lean) proves `labelled_graphs`. Sum $1/(2m_0m_1)$ over all accepted marked classes, using one realization per word, and multiply by $n!$. This counts labelled graphs with the marks removed.

## Running an example

The six values in each JSON row are the upper triangle in the order $aa,ab,aj,bb,bj,jj$. The following reads only [the order-16 word](examples/word16.json) and outputs its two marked graphs.

```sh
uv run --no-project --python 3.13 --with sympy==1.14.0 python - <<'PY'
import json
from pathlib import Path
from boundary import outputs

word = tuple(map(tuple, json.loads(Path("examples/word16.json").read_text())))
hits = list(outputs(word))
assert len(hits) == 2
for matrix, marks, levels in hits:
    print("ordered marks", marks, "degrees", list(map(sum, matrix.tolist())))
PY
```

[`boundary.py`](boundary.py) constructs the relative Gram matrix and shift, factors the characteristic polynomial over the rationals, finds the field square roots, groups vectors by residue and counts compatible subsets. [`boundary_local.py`](boundary_local.py) uses the same initial reconstruction and vector pool, then builds integral extensions separately at each prime. The index in the example is 12,288. There are five local choices at 2 and one at 3. Only two of the products reach weight 16. Their four-clique counts remain different after forgetting the marks.

For a small run from the order alone use `uv run --python 3.13 boundary_orders.py --through 6`. The [order enumerator](boundary_orders.py) grows possible moment entries subject to positivity, integrality and trace bounds. It never takes a candidate graph as input. Cost rises quickly. The [full check](boundary_checks.py) runs through eight and compares the output to the separate connected-graph census, which found the same nine unmarked classes through eleven.

| Order | Marked classes | Labelled graphs after forgetting marks |
| ---: | ---: | ---: |
| 1 | 0 | 0 |
| 2 | 0 | 0 |
| 3 | 2 | 3 |
| 4 | 7 | 21 |
| 5 | 0 | 0 |
| 6 | 8 | 360 |
| 7 | 0 | 0 |
| 8 | 20 | 25,200 |

## Other arguments and verification limits

- [Theorem Q](examples/Quartic.tex) includes a short substitution giving the four vertex degrees. The Lean theorem [`four_state_powers`](Witness.lean) proves there are exactly four for every exponent. [`Witness.Example.degrees`](Witness/Conclusion.lean) also gives their values at the first order. [Checks.lean](examples/Checks.lean) checks the permutation independently. The C++ code tests every block at each of the seven exponents from 17 to 23.
- [Audit.lean](Audit.lean) inspects all project declarations. [DependencyAudit.lean](DependencyAudit.lean) checks the stated proof links, checks the restrictions on the executable count and the integer formula, rejects dependencies of the subgroup selection on the graph construction or the old search, and replays the safe closure. The audit inspects compiler-generated partial helpers separately. When separate imports generate the same equation or congruence lemma, it compares the complete types, universe parameters and proof terms before counting the lemma once. No project theorem depends on them. A dependency check cannot validate a mathematical interpretation of a theorem by itself.
- No external review or acceptance of this revision is implied. The order criterion still leaves open a simple description of the possible orders.
