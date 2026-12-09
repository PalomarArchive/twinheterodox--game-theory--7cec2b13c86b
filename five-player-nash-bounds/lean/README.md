# Lean supplement for the five-player Nash bounds

Lean proves Theorems 1–3 from the real payoff tables and Nash best-response conditions. The statements in [Theorems.lean](NashBounds/Theorems.lean) include existence of a maximizing generic game, the odd rounding of the general bound, and the four simultaneous maxima on a common open set.

## Reproduce the checks

Use Lean 4.35.0, as selected by `lean-toolchain`. The Lake manifest pins Mathlib and its dependencies. From this directory, run

```sh
lake exe cache get
lake --wfail build
```

The generated Lean certificates are included in the source tree. To regenerate them with Python 3.9 or newer, run `python3 generate_boxes.py` and `python3 generate_comparisons.py` before the build. The box generator reads the integer payoff table and dyadic centers from [the original certificate](../checks/README.txt). It computes a dyadic inverse candidate at each center. Lean checks each candidate against the payoff equations. The comparison generator translates the two published JSON payoff tables. Lean performs the equilibrium counts itself. The first build may take several minutes.

To build just Theorems 1–3, run `lake --wfail build NashBounds.Theorems`.

## Compare the theorem statements

[Challenge.lean](Challenge.lean) states the three results and defines their mathematical objects using only Mathlib. [Solution.lean](Solution.lean) proves those statements from the development, including the equivalence between the subtype and finite-set counts in Theorem 2. Run `lake comparator` with Bubblewrap installed to compare the statements and check the solution's axiom dependencies. The statement-only placeholders in `Challenge.lean` are part of the comparison format.

## Coverage by theorem

- **Theorem 1, lower bound.** The box tests give 191 distinct equilibria with nonsingular active Jacobians and strict fixed-player best responses. The inverse function theorem gives simultaneous persistence on an open set of payoff tables. Sard's theorem and the dimension bound for fixed-player indifference give fully regular games in that open set. [Witness](NashBounds/Witness.lean) · [Persistence](NashBounds/GamePersistence.lean) · [Genericity](NashBounds/Generic.lean)
- **Theorem 1, upper bound.** Lean derives the index sum from the clipped payoff map, gives the local square and interior bounds, and enumerates the 4,096 three-cube orientations. The two compatibility arguments rule out 143 equilibria with at most three mixers. The four- and five-mixer caps are 90 and 44. Oddness reduces the resulting bound of 276 to 275. [Index theorem](NashBounds/EquilibriumIndex.lean) · [Local counts](NashBounds/LocalCounts.lean) · [Five-player counts](NashBounds/FiveCounts.lean) · [Nonconstant rows](NashBounds/OpponentSquares.lean) · [Mixed-sign faces](NashBounds/MixedDefects.lean)
- **Theorem 2.** Each square contributes to (m-2) three-face restrictions. Each vertex contributes a pure equilibrium to one restriction per choice of three incoming edges. The averaging proof sums the local inequalities, and the face caps and index parity give the rounded bound. [Restricted counts](NashBounds/RestrictedCounts.lean) · [General bound](NashBounds/GeneralTheorem.lean)
- **Theorem 3.** The construction assigns a distinct regular equilibrium to each derangement in the interior and in the relative interior of each specified facet. All four families persist in a common open set. The derangement cap proves maximality on every face. [Facet construction](NashBounds/FacetConstruction.lean) · [Interior construction](NashBounds/InteriorConstruction.lean) · [Exact maxima](NashBounds/FaceCap.lean)

The formalization proves the derangement cap using polynomial interpolation on a grid. At the factored payoff table, each grid point except those associated with derangements admits a basis polynomial that is a multiple of a payoff row. Perturbing the table preserves enough independent columns to bound the number of regular roots. The paper cites McKelvey and McLennan for this cap. [Grid columns](NashBounds/DerangementColumns.lean) · [Rank argument](NashBounds/DerangementBound.lean)

Lean checks the 191 witness points by number of mixers and proves their index sum is one. It also checks the comparison games by exact linear and quadratic elimination. The first has 145 boundary and 44 interior equilibria. The second has 154 boundary and 27 interior equilibria. [Witness layers](NashBounds/WitnessLayers.lean) · [Witness indices](NashBounds/WitnessIndices.lean) · [Comparison counts](NashBounds/ComparisonCertificates.lean)

The main statements print their axiom dependencies during the build. All three use `propext`, `Classical.choice`, and `Quot.sound`. The finite checks use kernel reduction through `decide +kernel`.

Prepared with Codex. The repository's Apache License 2.0 applies to project-owned code and data.
