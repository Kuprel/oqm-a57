# Lean proofs for the first two A57 manuscripts

[Current results](README.md) · [Proof guide for the four questions](BOUNDARY.md)

The [statement file](A57/Statement.lean) is the entry point for both targets. The [audit log](output/verification.txt) prints the definitions, statements, axioms and replay results. PDF links point to the archived copies of these papers. Names without the prefix `A57.` belong to `SpectralMixing`.

## What the quantifiers mean

* The most direct statements are [`A57.enumeration_walk`](A57/Statement.lean#L113) and [`A57.primitive_walk`](A57/Statement.lean#L149). They state convergence of the time integral divided by $T$ with the ordinary squared complex norm and a unique limiting matrix of the claimed rank. The second uses counts of vertices at stated distances and connectivity of the corresponding distance graphs.
* The vertex type is arbitrary with a finite enumeration and decidable equality. The adjacency relation is that of a finite undirected simple graph. Decidability is used to form matrices. There is no bound on the number of vertices.
* [`A57.continuous_time_limit`](A57/Walk.lean#L17) proves convergence before the limit is used. [`timeAverage_eq`](math/MixingAverage.lean#L171) identifies the entrywise limit with [`averageMixing`](math/SpectralMixing.lean#L505). The sum in [`Modes.mixing`](math/SpectralMixing.lean#L134) is indexed by distinct eigenvalues. [`Modes.proj`](math/SpectralMixing.lean#L130) sums the whole block, retaining ties.
* [`A57.classification`](A57/Statement.lean#L25) is an existence equivalence for every graph, with the actual integral on the right. [`A57.pencil_classification`](A57/Statement.lean#L43) gives the same equivalence with the matrix test in the main paper. Connectivity and rank are conclusions on the graph side. Neither is a hypothesis for choosing the input data.
* The [finite enumerator](math/MixingRecipe.lean#L121) is a Lean definition on bounded data. [`A57.exact_classification`](A57/Statement.lean#L89) proves membership for precisely the connected rank-two graphs. [`A57.exact_outputs`](A57/Statement.lean#L98) quantifies over **arbitrary rational matrices** and ensures every returned matrix is an adjacency matrix.
* [`A57.unlabelled_classification`](A57/Statement.lean#L75) is a bijection for each finite vertex set. [`Layers.Target`](math/MixingCodes.lean#L168) uses the time average. [`Layers.codeSetoid`](math/MixingCodes.lean#L181) uses a permutation of labels, transport of spaces and agreement at the target free positions. [`Layers.graphSetoid`](math/MixingCodes.lean#L171) uses graph isomorphism. [`Layers.realize`](math/MixingCodes.lean#L195) maps each code class to its graph class.
* [`A57.primitive_time_rank`](A57/Statement.lean#L80) requires [`DistanceRegular`](math/DistanceRegularGraphs.lean#L149) and [`Primitive`](math/DistanceRegularGraphs.lean#L162). The former includes connectivity and all intersection counts. The latter is connectivity of every positive distance graph through the diameter. The answer is one at order two and the order otherwise, including the singleton.

## Reading the construction

| Paper data | Lean data | Exact correspondence |
| --- | --- | --- |
| Integer layers and their span | [`Layers.alphabet`](math/MixingIntegers.lean#L20), [`Layers.palette`](math/MixingIntegers.lean#L24), [`Layers.spaces`](math/MixingTables.lean#L20), [`Layers.Full`](math/MixingLayers.lean#L51) | The palette is finite. Symmetry, dimension and commutation apply to the span. A basis of precisely the required size exists by [`Layers.Full.bounded_basis`](math/MixingCoordinates.lean#L136). |
| Loop line and two stars | [`Layers.Loops`](math/MixingLocal.lean#L28), [`Layers.Table.Valid`](math/MixingTables.lean#L62), [`Layers.Table.Covers`](math/MixingLinear.lean#L24) | Loop evaluations are distinct at the marks. Each other loop has one affine coefficient valid for all layers. The free pairs are oriented with a mark first. Coverage is a property of the space. |
| Finite arithmetic | [`Layers.Exact.Recipe`](math/MixingRecipe.lean#L24), [`Layers.Exact.Recipe.Ready`](math/MixingRecipe.lean#L58), [`Layers.Exact.Recipe.WordTest`](math/MixingRecipe.lean#L86), [`Layers.Exact.Recipe.run`](math/MixingRecipe.lean#L98) | Raw digits, loop differences and incidence tests, Cramer’s rule and two Gram determinant checks. The skew basis is checked independently of the word. |
| Linear completion | [`Layers.Table.Valid.complete`](math/MixingTables.lean#L89), [`Layers.Table.Valid.extend`](math/MixingLinear.lean#L77) | Inverse of restriction to the chosen positions with both marked loops set to zero. A choice of basis and ordering gives the displayed inverse matrix. |
| Exclusion test (1) | [`Layers.alternatingSpace`](math/MixingPencil.lean#L22), [`Layers.Table.Valid.pencil`](math/MixingPencil.lean#L186), [`Layers.Table.Valid.accept_iff`](math/MixingPencil.lean#L228) | The columns in the paper represent a map on a fixed skew subspace. Their independence is its injectivity. [`Layers.alternating_span`](math/MixingPencil.lean#L34) allows just the integer generators. |
| Rational scores and words | [`Layers.Table.Valid.rules`](math/MixingLinear.lean#L207), [`Layers.Table.Rules.Accept`](math/MixingLinear.lean#L138), [`Layers.Code`](math/MixingCodes.lean#L40) | Page 8 supplies the comparison form of (1). An accepted word in a valid covering table makes a code. The chosen functional acts on all forms before testing any output. |
| Output and inverse | [`Layers.Code.graph`](math/MixingCodes.lean#L57), [`Layers.Code.matrix_eq`](math/MixingCodes.lean#L94), [`Layers.Compatible`](math/MixingRecovery.lean#L19) | The completion equals the adjacency matrix of the drawn graph. In (5) the polynomial coefficients may vary with the vertex. Symmetry of the unknown is a consequence. |
| Relabelling | [`Layers.Code.Carries`](math/MixingCodes.lean#L104), [`Layers.Code.equivalent_iff`](math/MixingCodes.lean#L149) | Only transport of the space and the free coordinates of the target are compared. Different bases and markings can encode the same graph. |

## A construction for rank-two average mixing

**[Page 1](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=1)** · Theorem 1 covers all finite vertex sets and gives a bijection on isomorphism classes.

- [`A57.classification`](A57/Statement.lean#L25) uses [`Layers.Code.generates`](math/MixingCodes.lean#L79), [`timeAverage_eq`](math/MixingAverage.lean#L171)
- [`A57.unlabelled_classification`](A57/Statement.lean#L75) uses [`Layers.realize_bijective`](math/MixingCodes.lean#L199), [`Layers.Code.equivalent_iff`](math/MixingCodes.lean#L149)

**[Page 2](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=2)** · Integer generators and coordinates exist for every valid pair of distinct loop labels. The word tests use one linear map per free pair.

- [`A57.coordinates`](A57/Statement.lean#L34) uses [`Layers.Full.coordinates`](math/MixingCoordinates.lean#L81), [`Layers.Full.bounded_basis`](math/MixingCoordinates.lean#L136)
- [`Layers.Table.Valid.word_count`](math/MixingTables.lean#L75)
- [`Layers.Table.Valid.pencil_sum`](math/MixingPencil.lean#L213)
- [`A57.pencil_classification`](A57/Statement.lean#L43) uses [`Layers.Table.Valid.accept_iff`](math/MixingPencil.lean#L228)

**[Page 3](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=3)** · The specified four-vertex table is valid and covered. Its unique accepted word gives a four-cycle.

- [`Layers.Four.unique_word`](math/MixingFour.lean#L201) uses [`Layers.Four.word_iff`](math/MixingFour.lean#L176), [`Layers.Four.completed`](math/MixingFour.lean#L111)
- [`Layers.Four.example_result`](math/MixingFour.lean#L220) uses [`Layers.Four.example_cycle`](math/MixingFour.lean#L193), [`Layers.Four.example_matrix`](math/MixingFour.lean#L190), [`Layers.Four.valid`](math/MixingFour.lean#L85), [`Layers.Four.covers`](math/MixingFour.lean#L103)

**[Page 4](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=4)** · The exponential has the asserted Cesàro limit, including coincident energies. The Gram representation and the two-state lemma apply.

- [`A57.continuous_time_limit`](A57/Walk.lean#L17) uses [`Modes.amplitude`](math/MixingAverage.lean#L42), [`Modes.probability`](math/MixingAverage.lean#L83), [`Modes.mean_probability`](math/MixingAverage.lean#L119)
- [`Modes.mixing_independent`](math/MixingBasis.lean#L57) uses [`Modes.proj_independent`](math/MixingBasis.lean#L43)
- [`Modes.repeated_iff`](math/SpectralMixing.lean#L249) uses [`Modes.gram`](math/SpectralMixing.lean#L142), [`Modes.outer_det`](math/SpectralMixing.lean#L227), [`Modes.mixing_line`](math/SpectralMixing.lean#L176)

**[Page 5](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=5)** · Splitting follows from a minimum-support row. The two marked rows determine the whole space.

- [`Modes.exists_split`](math/MixingBasis.lean#L160) uses [`Modes.cross_zero`](math/MixingBasis.lean#L132)
- [`Layers.Full.frame`](math/MixingLayers.lean#L110)
- [`Layers.Full.coordinates`](math/MixingCoordinates.lean#L81) uses [`Layers.Full.two_rows`](math/MixingCoordinates.lean#L39), [`Layers.Full.two_loops`](math/MixingCoordinates.lean#L55), [`Layers.Full.stars`](math/MixingCoordinates.lean#L74)
- [`Pattern.Valid.one_center`](math/MixingSeeds.lean#L36)
- [`Pattern.Valid.choose_chart`](math/MixingSeeds.lean#L115) uses [`Pattern.Valid.star_span`](math/MixingSeeds.lean#L85)

**[Page 6](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=6)** · The commutator test is independent of the generating set. Injectivity is equivalent to the power condition and disjoint support.

- [`Layers.alternating_span`](math/MixingPencil.lean#L34)
- [`Layers.Table.Valid.pencil_iff`](math/MixingPencil.lean#L218) uses [`Layers.separated_iff`](math/MixingPencil.lean#L141), [`Layers.alternating_entry`](math/MixingPencil.lean#L83), [`Layers.local_iff`](math/MixingLocal.lean#L60)

**[Page 7](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=7)** · Soundness, completeness, coverage and constancy within a family hold at every order.

- [`A57.integer_classification`](A57/Construction.lean#L43) uses [`Layers.integer_span`](math/MixingIntegers.lean#L125), [`Layers.sign_layer`](math/MixingIntegers.lean#L82), [`Layers.power_palette`](math/MixingIntegers.lean#L43), [`Layers.sound`](math/MixingLocal.lean#L116), [`Layers.rank_of_loops`](math/MixingLocal.lean#L96), [`pattern_exists`](math/MixingPatterns.lean#L217)
- [`A57.components`](A57/Construction.lean#L54) uses [`Layers.Table.Valid.reachable_iff`](math/MixingLinear.lean#L29), [`count_walks`](math/SpectralMixing.lean#L508)
- [`A57.same_family`](A57/Statement.lean#L60) uses [`Layers.Table.Valid.same_mixing`](math/MixingPartition.lean#L74), [`Layers.Table.Valid.commute`](math/MixingPartition.lean#L81)

**[Page 8](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=8)** · Rational comparisons preserve acceptance and all edge scores, including at rejected words.

- [`A57.linear_words`](A57/Construction.lean#L48) uses [`Layers.Table.Valid.linear_conditions`](math/MixingLinear.lean#L96), [`Layers.Table.Valid.rules_spec`](math/MixingLinear.lean#L212)
- [`Layers.Table.Valid.rational_unit`](math/MixingRational.lean#L85) uses [`Layers.Table.Valid.score_exact`](math/MixingRational.lean#L77), [`Layers.project_space`](math/MixingRational.lean#L26)

**[Page 9](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=9)** · The space is recovered by linear equations. Coordinate changes preserve outputs. Isomorphism is equivalent to transport of spaces and matching free coordinates.

- [`A57.recover_layers`](A57/Construction.lean#L72) uses [`Layers.recover_iff`](math/MixingRecovery.lean#L56)
- [`A57.unique_layer_space`](A57/Construction.lean#L59) uses [`Layers.Table.Valid.intrinsic`](math/MixingPartition.lean#L33), [`Modes.Split.unique`](math/MixingFamilies.lean#L55)
- [`Layers.Table.Valid.same_outputs`](math/MixingPartition.lean#L53)
- [`Layers.Table.Valid.graph_injective`](math/MixingPartition.lean#L86)
- [`Layers.Table.Valid.size_bound`](math/MixingPartition.lean#L97)
- [`A57.codes_iso`](A57/Statement.lean#L69) uses [`Layers.Code.carries_iff`](math/MixingCodes.lean#L114), [`Layers.compatible_reindex`](math/MixingCodes.lean#L21)
- [`A57.unlabelled_classification`](A57/Statement.lean#L75) uses [`Layers.realize_bijective`](math/MixingCodes.lean#L199)

**[Page 10](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=10)** · Signed patterns and a finite, graph-independent alphabet give the alternative recipe.

- [`A57.connected_rank_two`](A57/Construction.lean#L26) uses [`Pattern.mem_allGraphs`](math/MixingSeeds.lean#L295), [`Pattern.Chart.sound`](math/MixingSeeds.lean#L220), [`Pattern.Chart.recover`](math/MixingSeeds.lean#L236), [`Alphabet.square_mem`](math/MixingAlphabet.lean#L127), [`Alphabet.charpoly_mem`](math/MixingAlphabet.lean#L52), [`Modes.endpoints`](math/MixingPatterns.lean#L183)
- [`Pattern.Chart.bit_count`](math/MixingSeeds.lean#L142)

**[Page 11](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=11)** · The rational procedure implements the construction word for word. The digit arrays, positions, basis subset and bits are all finite.

- [`A57.exact_classification`](A57/Statement.lean#L89) uses [`Layers.Exact.mem_enumerate`](math/MixingRecipe.lean#L124), [`Layers.Exact.Recipe.generates`](math/MixingExecute.lean#L135)
- [`A57.exact_outputs`](A57/Statement.lean#L98) uses [`Layers.Exact.Recipe.outputs`](math/MixingExecute.lean#L120), [`Layers.Code.matrix_eq`](math/MixingCodes.lean#L94)
- [`Layers.Exact.Recipe.encode`](math/MixingInputs.lean#L225) uses [`Layers.Full.bounded_basis`](math/MixingCoordinates.lean#L136), [`Layers.Exact.basis_exists`](math/MixingGram.lean#L156), [`Layers.Exact.Recipe.ready_iff`](math/MixingInputs.lean#L204)
- [`Layers.Exact.Recipe.ready_iff`](math/MixingInputs.lean#L204) uses [`Layers.Exact.Recipe.det_iff`](math/MixingInputs.lean#L154), [`Layers.Exact.Recipe.loops_iff`](math/MixingInputs.lean#L103), [`Layers.Exact.Recipe.covers_iff`](math/MixingInputs.lean#L59)
- [`Layers.Exact.Recipe.complete_eq`](math/MixingExecute.lean#L43) uses [`Layers.Exact.Recipe.solves`](math/MixingExecute.lean#L21), [`Layers.Exact.Recipe.at_cell`](math/MixingExecute.lean#L28)
- [`Layers.Exact.Recipe.test_iff`](math/MixingExecute.lean#L103) uses [`Layers.Exact.Recipe.gram_iff`](math/MixingExecute.lean#L91), [`Layers.Exact.Recipe.skew_span`](math/MixingExecute.lean#L74), [`Layers.Exact.image_iff`](math/MixingGram.lean#L169), [`Layers.Exact.gramDet_iff`](math/MixingGram.lean#L103)
- [`Layers.Exact.gramDet_iff`](math/MixingGram.lean#L103) uses [`Layers.Exact.exactDet_eq`](math/MixingGram.lean#L84), [`Layers.Exact.rowDet_eq`](math/MixingGram.lean#L70)

**[Page 12](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/Construction.pdf#page=12)** · The two formal targets share the proved time-average identity.

- [`A57.classification`](A57/Statement.lean#L25) uses [`timeAverage_eq`](math/MixingAverage.lean#L171)
- [`A57.primitive_time_rank`](A57/Statement.lean#L80) uses [`timeAverage_eq`](math/MixingAverage.lean#L171)
- [`A57.walk_rank_iff`](A57/Walk.lean#L50) uses [`A57.continuous_time_limit`](A57/Walk.lean#L17), [`timeAverage_eq`](math/MixingAverage.lean#L171)
- [`A57.enumeration_walk`](A57/Statement.lean#L113) uses [`A57.exact_outputs`](A57/Statement.lean#L98), [`A57.walk_rank_iff`](A57/Walk.lean#L50)
- [`A57.primitive_walk`](A57/Statement.lean#L149) uses [`A57.counted_intersections`](A57/Statement.lean#L123), [`A57.primitive_time_rank`](A57/Statement.lean#L80), [`A57.walk_rank_iff`](A57/Walk.lean#L50)

## Rank two and full rank in quantum walks

**[Page 1](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=1)** · Theorem 1 is a recognition criterion for every nonempty finite simple graph. Both directions use the same swap polynomial.

- [`A57.rank_two`](A57.lean#L9) uses [`symmetric_classification`](math/SpectralMixing.lean#L485)
- [`A57.continuous_time_limit`](A57/Walk.lean#L17) uses [`meanWalk_tendsto`](math/MixingAverage.lean#L158)
- [`count_walks`](math/SpectralMixing.lean#L508)

**[Page 2](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=2)** · Both spectral cases, polynomial swaps and the general multiplicity bound include their converses.

- [`A57.rank_two`](A57.lean#L9) uses [`Modes.simple_iff`](math/SpectralMixing.lean#L458), [`Modes.repeated_iff`](math/SpectralMixing.lean#L249), [`Modes.swap_iff`](math/SpectralMixing.lean#L382)
- [`A57.multiplicity`](A57/Consequences.lean#L21) uses [`Modes.full_projections`](math/MixingMultiplicity.lean#L50), [`Modes.independent_states`](math/MixingMultiplicity.lean#L82), [`Modes.represented_state`](math/MixingMultiplicity.lean#L92)

**[Page 3](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=3)** · Repeated energies, parity, degree dependence, leaves and the exact tree classification use their displayed hypotheses.

- [`A57.repeated_structure`](A57/Consequences.lean#L29) uses [`Modes.connected_column`](math/MixingClasses.lean#L101), [`Modes.Split.integer_energy`](math/MixingClasses.lean#L200), [`Modes.Split.even_classes`](math/MixingClasses.lean#L269)
- [`A57.degree_formula`](A57/Consequences.lean#L35) uses [`Modes.degree_line`](math/MixingDegrees.lean#L82), [`Modes.sum_mixing`](math/MixingDegrees.lean#L38)
- [`A57.leaf_simple`](A57/Consequences.lean#L42) uses [`Modes.leaf_injective`](math/MixingLeaves.lean#L97)
- [`A57.rank_two_trees`](A57/Consequences.lean#L47) uses [`Leaf.two_arm`](math/MixingLeaves.lean#L200), [`Leaf.no_twins`](math/MixingLeaves.lean#L180), [`Modes.arm_equation`](math/MixingLeaves.lean#L105), [`Modes.arm_bound`](math/MixingLeaves.lean#L122)

**[Page 4](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=4)** · Theorem 2 uses actual graph distances. Centered balls give the commuting witness.

- [`A57.primitive_rank`](A57/Distance.lean#L18) uses [`Intersections.commutes`](math/DistanceRegularGraphs.lean#L396), [`Intersections.green_lap`](math/DistanceRegularGraphs.lean#L339), [`Intersections.flux`](math/DistanceRegularGraphs.lean#L306)

**[Page 5](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=5)** · The endpoint identity yields alternation. Primitivity excludes every nonzero relation except at order two.

- [`A57.primitive_time_rank`](A57/Statement.lean#L80) uses [`A57.primitive_rank`](A57/Distance.lean#L18), [`Intersections.diagonal_lap`](math/DistanceRegularGraphs.lean#L373), [`Intersections.green_diff`](math/DistanceRegularGraphs.lean#L362), [`Intersections.alternates`](math/DistanceRegularGraphs.lean#L460), [`Modes.diagonal_zero`](math/DistanceRegularGraphs.lean#L35), [`no_alternation`](math/DistanceRegularGraphs.lean#L513), [`order_two`](math/DistanceRegularGraphs.lean#L549)

**[Page 6](https://github.com/Kuprel/oqm-a57/blob/a454dc713acff1335bc88544d433d9e8a62aa459/output/pdf/A57.pdf#page=6)** · The original criterion and the distance-regular result, including the formulation with actual cardinalities, are in the statement build.

- [`A57.rank_two`](A57.lean#L9) uses [`symmetric_classification`](math/SpectralMixing.lean#L485)
- [`A57.primitive_rank`](A57/Distance.lean#L18) uses [`A57.primitive_full_rank`](A57/Distance.lean#L10)
- [`A57.primitive_time_rank`](A57/Statement.lean#L80) uses [`A57.primitive_rank`](A57/Distance.lean#L18)
- [`A57.primitive_walk`](A57/Statement.lean#L149) uses [`A57.counted_intersections`](A57/Statement.lean#L123), [`A57.primitive_time_rank`](A57/Statement.lean#L80), [`A57.walk_rank_iff`](A57/Walk.lean#L50)

## What is checked automatically

Each source page has a `% proof` comment for every row above. The first name is the theorem and the others are supporting results. [DependencyAudit.lean](DependencyAudit.lean) reads both TeX files and follows project proof bodies to check the indicated links. It also checks the definitions used to select and compare codes for a dependence on graphs or the target. The scripts check the existence of the links. Matching the meaning of the prose and the Lean statements still requires reading both.

The proofs use classical linear algebra. [The forward program](math/MixingRecipe.lean) enumerates only bounded data and rational matrices. [Demo.lean](Demo.lean) executes it for the table on page 3 and checks every word, independently of the proof of that example. The Python and C++ implementations, sample outputs, diagrams, bibliographic claims and optional exploratory work are outside Lean. None are used as assumptions, oracles or proof certificates.
