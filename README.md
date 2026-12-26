# Graph Homomorphism Inequalities via Entropy and Transport

Lean companion to the English draft of 26 December 2026. The paper was initiated and coordinated by Ruonan Li and Chuandong Xu. The proofs and formalization were developed using AI. The support files contain the required finite entropy, measure, graph and kernel arguments. Mathlib and its dependencies are obtained separately under their own terms.

## Reproduction

Use Git and elan. The toolchain file selects Lean 4.30.0 and the Lake manifest pins Mathlib v4.30.0 and its dependencies. Run these commands in the repository root.

```sh
lake exe cache get
lake build
```

Import `Papers.EntropyTransport`. The entry point checks 30 statements and prints their axioms. The results use only `propext`, `Classical.choice` and `Quot.sound`. No additional mathematical inputs are premises of the main results. The code uses `EntropyTransport` for the paper and `ETCore`, `ETBase` and `ETKernel` for the supporting results. In the table below, names without a namespace prefix belong to `EntropyTransport`.

## Theorems

| English draft | Checked declarations |
| --- | --- |
| Theorems 1 and 2 | `criteria`, `ETCore.pointwise_iff`, `ETCore.transport`, `balanced_average` |
| Section 2 and Corollary 3 | `ETCore.type_card_bounds`, `ETCore.type_probability_bounds`, `log_order_lower`, `ETCore.Padded.few_orbits`, `few_orbit_failure` |
| Section 3 and Corollary 4 | `colored_iff`, `ETCore.Factors.block_power`, `ETCore.EdgeTables.Compatible.type_realization`, `ETCore.Certificate.compose`, `colored_compose` |
| Theorem 5 | `ETCore.Decoration.exists_minimizers`, `ETCore.Decoration.defect`, `ETCore.Decoration.decorated`, `independent_equality` |
| Corollary 6 | `ETCore.Pieces.replace`, `ETCore.Pieces.replace_simple`, `Assembly.source_iso`, `Assembly.compare` |
| Theorem 7 | `Switch.determines_iff`, `Switch.witnesses`, `Switch.separates_maximum`, `Switch.separates_average` |
| Theorem 8 | `Pins.ordered_orbit`, `Pins.support_orbits` |
| Theorem 9 | `Collapse.concentration`, `Collapse.edge_uniform`, `Collapse.holder_of_collapse`, `Collapse.rectangular`, `Collapse.weakly_norming_iff` |

## Reading the statements

* `ETCore.Compares F G c` quantifies over all unit-interval graphons and uses the density of G raised to the real power c as the lower bound. The criteria require positive c, a nonempty target and no isolated vertices. The proof includes the empty source. In `ETCore.Pointwise` the maximum test is an existence statement over maps from F to G, so an empty set of maps fails. The input laws have rational masses and the order bound is included.
* `ETCore.Certificate` fixes one distribution before the finite alphabets, positive reference laws and compatible tables. Pullback retains separate coordinates at coincident images. The tests allow zero and irrational entries of the table. Edge loads count unordered edges. `colored_iff` equates the witnesses themselves. `few_orbit_failure` gives a single finite simple counterexample with an induced retract, both orbit bounds and the same strict failure.
* The defect identity and equality criterion require positive finite data. The measurable inequality permits zeros and uses arbitrary probability spaces. Potentials are indexed independently at every occurrence for each supported map. The chosen reference tuple in the target construction can be any tuple. The product formula holds for each such choice.
* Replacement keeps one label per contributed edge. The corrected comparison uses positive vertex-piece densities. The weak comparison holds without this restriction. For simple graphs the endpoint map must be injective. `Assembly.Uniform` fixes the attachment positions also under orientation reversal, while allowing internal vertices to be renamed.
* `Switch.witnesses` gives a single pair of probability measures on sequences of 16 symbols, with all finite injection laws specified before the choice of the graphs. Their subset entropies agree. The strict comparison for cyclic sources holds for every individual map, for every fixed probability average, and for the maximum when the set of maps is nonempty.
* `Pins.support_orbits` is pointwise for each positive atom. An automorphism witnessing one edge need not witness other edges. `Collapse.WeaklyNorming` uses the norm axioms on bounded symmetric kernels on the unit interval modulo equality almost everywhere. The supported map in Theorem 9 has vertex image exactly equal to the two endpoints of one edge.

## Proof choices

The proof of the order bound pads a fixed graph by isolates. The exact-type estimates, projection to the labels, common test distribution, information limit, independent potentials, and conditioning on the switches use the arguments of the paper. The empirical tests in Section 3 use the stated radius and run over all positive lengths. The formalization uses natural logarithms throughout, including the switch calculation. For the graphon replacement bound it passes from finite kernel integration to simultaneous approximation. For support rigidity it uses ordered pinned marginals and inclusion-exclusion.

For Theorem 9 the forward argument iterates the transport, takes a limit and derives uniformity of the image edge. The proof derives the norm axioms from the mixed inequality. In the other direction it proves the needed finite rectangular inequality directly. The triangle inequality for symmetric kernels is applied to powers of finite blocks. A further tensor factor at an edge maximizing the ratio of the two orientations aligns all the inequalities and cancels in the logarithmic average. The general results cited for rectangular kernels are not taken as hypotheses. The scope is the stated graph comparisons and proofs, excluding the historical discussion and general characterizations cited for context.

## Version and license

The `v1.0.0` tag corresponds to the first version of this paper proposed for Hexagon. The verification covers the statements and proof steps identified above.

The original Lean sources, build configuration and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). The manuscript is outside the scope of this license. Lean, Mathlib and other dependencies obtained during the build retain their own licenses.
