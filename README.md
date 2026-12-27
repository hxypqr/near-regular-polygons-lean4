# Inverse spectra of nearly regular polygons

A Lean 4 proof of the main results of Xiyu Hu, [We Can Hear the Shape of a Nearly Regular Polygon](https://hexagonmath.org/2612.02187v2). The [article](https://hexagonmath.org/src/2612.02187v2) supplies the numbering used here. Some intermediate proofs differ from the article.

## What the theorem says

For every **n ≥ 3** there is an ε > 0 with the following property. Let P be a convex n-gon within Hausdorff distance ε of the unit-side regular n-gon after a Euclidean isometry. If a planar convex body K has the same Dirichlet spectrum as P, including multiplicities, an isometry carries P onto K. The competitor may be far from the reference and may have infinitely many extreme points.

[Polygon.hear_near_regular](Polygon/HearNearRegular.lean) states this directly for compact convex sets with nonempty interior. It counts the extreme points of P and defines eigenvalue j by the Dirichlet min–max formula on (j+1)-dimensional spaces of smooth compactly supported test functions in the interior. The only initial parameters are n and the proof of 3 ≤ n. The proof constructs the regular reference and discharges both the wave and geometric conditions.

| Manuscript | Lean endpoint | Scope |
| --- | --- | --- |
| 1.1 | [hear_near_regular](Polygon/HearNearRegular.lean) | All n ≥ 3 and all planar convex competitors |
| 1.2 | [all_complete](Polygon/HeatSpectrumClosed.lean) | 4n distinct heat times in any (0,b), b > 0, or the first J eigenvalues for some fixed J ≥ 1 |
| 1.3 | [all_germs](Polygon/HeatSpectrumConsequences.lean) | Generic heat observations, with the minimal scalar count for analytic generation |
| 1.4 | [HeatJetSpan.all_degrees](Polygon/HeatSpectrumJets.lean) | Every degree k ≥ 0, for n ≥ 5 with n ≠ 6 |

[CheckMain.lean](CheckMain.lean) tests fourteen statements. [Verification.txt](Verification.txt) records the statements, dependency checks and kernel replay for this revision. See [COVERAGE.md](COVERAGE.md) for a proof guide and a separate inventory of alternative reductions.

## Stability

[all_heat_range](Polygon/HeatSpectrumConsequences.lean) gives the exact positive exponent range for the chosen heat data. The same positive estimates hold for a fixed finite initial spectrum. Optimality of 1/n for ordered eigenvalues at high orders is outside this result.

| Order | Theorem | Sufficient distinct heat times | Sharp range for heat data |
| --- | --- | --- | --- |
| 3 | [triangle_exact_range](Polygon/HeatSpectrumExact.lean) | 10 | 0 < α < 1/6 |
| 4 | [square_exact_range](Polygon/HeatSpectrumExact.lean) | 14 | 0 < α < 1/4 |
| n ≥ 5 | [high_fixed](Polygon/HeatSpectrumClosed.lean) | 4n | 0 < α ≤ 1/n |

**`Polygon.low_complete`** proves rigidity and stability both with the manuscript's 4n observations and with 4n−2. Every time lies in a prescribed interval (0,b) with b > 0. These are sufficient counts. Minimality is open here. In [FixedObservations](Polygon/HeatSpectrumSelect.lean) the times and one positive eigenvalue count J are chosen before α. Either data set alone suffices. The neighbourhood, error tolerance and stability constant may depend on α. The proof gives no numerical J. The competing domains can have curved boundaries or infinitely many extreme points.

**Endpoint failure holds even for pooled data.** [joint_corner_counterexample](Polygon/SharpTruncateHeatEndpoint.lean) supplies two nested bodies arbitrarily close to the reference. For every finite list of positive times, every finite J, and α ≥ (n−2)/(2n), both data discrepancies can be at most d while the gap exceeds C d^α, for arbitrary C > 0 and arbitrarily small positive d. [heat_necessary](Polygon/HeatSpectrumNecessary.lean) combines this with the degree obstruction α ≤ 1/n for heat data alone. The degree obstruction for individual ordered eigenvalues at higher orders is outside this result.

## From a measured wave sum to one period

[general_measured and hexagon_measured](Polygon/OrbitUnfoldMeasured.lean) construct the cutoffs, mesh and real coefficients for the general marked experiments and the twelve hexagon trials. For each fixed shape direction x the measured, unscaled complex wave sum has the expansion

    h^(r/2 - 1) • evaluate (tone B C (s • x)) U.realWeights
      + O_x(h^(r/2 - 3/4)),   0 ≤ s ≤ 1, h → 0+.

The spectral sum is defined in [OrbitHexWaveGeneral](Polygon/OrbitHexWaveGeneral.lean). Its coefficients are [explicit finite signed sums](Polygon/OrbitStageAll.lean) of spatial integrals. Neither result assumes a disk cover, equality to the expected period weights or a wave remainder. In particular the error is smaller than the displayed scale by a factor of h^(1/4). The expansion alone gives no nonvanishing or rank assertion.


[HeatSpectrumClosed](Polygon/HeatSpectrumClosed.lean) constructs one sufficiently fine tracked scan for each experiment. It supplies the two inputs to [hits_complete](Polygon/HeatSpectrumHits.lean) by proving `Arms.all_hits` and `hex_all_hits`. The division into merged time slots precedes the spatial partition.

1. [Separate origins](Polygon/OrbitCoincideSeparate.lean) using compactness on the pair of time circles and injectivity on a short free flight. The retained offsets of every allowed merged schedule form a sufficiently fine net.
2. [Recover the trajectory](Polygon/OrbitRecoverActual.lean) with the marked cuts included. [Cancellation across a cut](Polygon/OrbitRecoverMarked.lean) preserves its time, and [folding at a wall](Polygon/OrbitRecoverFold.lean) preserves the physical sample for the whole short interval.
3. [Compare two hits](Polygon/OrbitHitIncidence.lean) at one common offset avoiding finitely many bad samples on both paths. [Time translations](Polygon/OrbitUniqueShift.lean) correspond to cyclic rotations of the directed legs. [Primitivity](Polygon/OrbitUniqueMarked.lean) fixes the origin modulo the period.
4. [Scan.hits](Polygon/OrbitHitActual.lean) gives positive-measure hits in one cluster of circular diameter at most 2d for each matching representative, and zero weight almost everywhere for the others. [Stitching](Polygon/OrbitUnfoldStitch.lean) and [integration](Polygon/OrbitUnfoldRegistry.lean) now recover the period. This uses the separating subdivision, with no assertion for arbitrary coarse scans.

**Normalization.** The full sum over image choices on full disks carries a factor of 2 to the power minus the number of side cuts. Separately, the exhaustive marked list repeats an oriented physical cycle r times the product of its arm stabilizer sizes. [Mark.card](Polygon/OrbitDensityMark.lean) and [Mark.invariant](Polygon/OrbitDensityMarkSum.lean) justify grouping. The scaled route divides by this positive multiplicity before using [ScaledData.generation](Polygon/OrbitDensityScaledData.lean). The 48-entry hexagon table fixes its starting label and lists distinct directed placements.

## Analytic generation and Taylor polynomials

[all_germs](Polygon/HeatSpectrumConsequences.lean) and [all_degrees](Polygon/HeatSpectrumJets.lean) use the constructed comparisons. The latter uses the raw heat jets alone even above order n in its stated range.

[HeatGermTheorem](Polygon/HeatGermTheorem.lean) proves `triangle_germs` and `square_germs`. Almost every tuple of three or seven times, respectively, in any nonempty open subset of the positive real line generates **all** dihedral invariant analytic germs on the marked slice by analytic composition. The same tuple works for every germ. Both counts are minimal even among arbitrary invariant analytic scalar measurements. This minimality concerns analytic recovery on the slice. The least number sufficient for stability against arbitrary convex competitors remains open.

* [HeatGermMinimalQuotient](Polygon/HeatGermMinimalQuotient.lean) identifies the quotient of the augmentation ideal by its square with the space of generator rows. [HeatGermMinimal](Polygon/HeatGermMinimal.lean) proves the lower bound by differentiating the factorizations in generator coordinates.
* [HeatGermGeneration](Polygon/HeatGermGeneration.lean) recovers any invariant germ from unnormalized heat data. For general n, [block_germs](Polygon/HeatGermBlocks.lean) uses exactly the wave hypotheses of `block_complete`. Its count is the intrinsic dimension of the quotient, bounded by the binomial coefficient (3n−3 choose n) minus one.
* [HeatJetTheorem](Polygon/HeatJetTheorem.lean) treats **linear** spanning including products, with arbitrary Taylor order k. Order zero is unconditional. For n ≥ 5 other than six, `axis_span` requires [AxisAt](Polygon/HeatJetAxis.lean) for each positive d ≤ k. The earlier `AxisData` suffices through order n. The reduction gives the span even without adjoining constants. It uses [unprojected spectral transfer](Polygon/HeatJetSpanTransfer.lean), [mirror moments](Polygon/AllOrderMomentGrid.lean), and [highest-degree detection](Polygon/HeatJetSpan.lean).
* [SharpPerimeter](Polygon/SharpPerimeter.lean) computes the nonzero difference of the two order-n perimeter coefficients on the explicit perturbation arcs. [SharpPerimeterHeat](Polygon/SharpPerimeterHeat.lean) proves that for every b > 0 a heat time in (0,b) separates their order-n coefficients. Both statements hold at all orders n ≥ 3 without wave hypotheses.


### Exponential rates along analytic curves

[ShapeRateTheorem](Polygon/ShapeRateTheorem.lean) proves the Section 3 expansion in the marked slice at every order. Let the parameter be any real-analytic curve p through zero, let k be any natural number and let 0 < c < regularCut(n)². After subtraction of the area, perimeter and angle terms, the k-th Taylor coefficient divided by exp(−c/t) tends to zero as t decreases to zero. The assumptions on p concern its germ at zero. No high-order wave hypothesis enters this statement.

* [ShapeRateLine](Polygon/ShapeRateLine.lean) chooses the cutoff with the required strict margin and identifies the constant term with the explicit angle sum.
* [ShapeRateCurve](Polygon/ShapeRateCurve.lean) proves that truncating an analytic observable through degree k preserves its k-th Taylor coefficient after composition with p. A single linear functional then extracts this coefficient at every time.
* [ShapeRateSpan](Polygon/ShapeRateSpan.lean) and `geometric_jet_span` give linear recovery of the degree-k Taylor polynomials of area, perimeter and the angle sum from raw heat jets on any nonempty open set of positive times. For full spanning see [all_degrees](Polygon/HeatSpectrumJets.lean) in the stated range.

### Compactness from two eigenvalues

[TwoModeDiameter](Polygon/TwoModeDiameter.lean) proves the trial-sine diameter inequality for every planar convex body and every 0 < s < 1. In the paper's indexing the bound reads

$$
\lambda_2(K) \leq \frac{\lambda_1(K)}{(1-s)^2}
                  + \frac{\pi^2}{s^2\operatorname{diam}(K)^2}.
$$

Lean numbers these eigenvalues 0 and 1 and clears the diameter denominator. [Smooth sine trials](Polygon/TwoModeSine.lean) approach the optimal transverse Rayleigh quotient. [Translation averaging](Polygon/TwoModeAverage.lean) selects a nonzero trial in a slab. [Two contractions](Polygon/TwoModePacking.lean) toward opposite endpoints put disjoint trials inside the original domain. The proof uses smooth approximations at both variational levels.

[TwoModeAverageWidth](Polygon/TwoModeAverageWidth.lean) gives the sharp lower bound π²/w² for every eigenvalue, with w the minimum width. [TwoModeCompactness](Polygon/TwoModeCompactness.lean) proves subsequential compactness and convergence of each ordered eigenvalue from a uniform upper bound on the first and a positive lower bound on the gap. [HeatSpectrumCanonical](Polygon/HeatSpectrumCanonical.lean) uses this proof to choose the spectral cutoff. The earlier packing argument remains available separately.

## Unconditional spectral rigidity

* [RegularInverse](Polygon/RegularInverse.lean) proves `Polygon.regular_inverse`. For every n ≥ 3 the unit-side regular n-gon is determined by its full Dirichlet spectrum among **all planar convex bodies**. This result uses the exact reference polygon. Its proof applies the sector heat coefficient, the convex erosion formula and the equality case of the geometric inequality.
* The same file proves `Polygon.triangle_finite` and `Polygon.triangle_inverse`. Near the equilateral triangle, one finite initial spectrum determines the first triangle among all triangles. The uniform stability exponent is 1/3.
* [OrbitSectorTheorem](Polygon/OrbitSectorTheorem.lean) proves the heat coefficient used here. The Gaussian harmonic tests satisfy the heat equation by Cartesian differentiation. [OrbitSectorComparison](Polygon/OrbitSectorComparison.lean) proves uniqueness of the heat evolution on the unbounded sector. Angular completeness and a Laplace transform then identify the sector expansion.

## Finite heat observations

* [HeatSampleBasis](Polygon/HeatSampleBasis.lean) proves `triangle_heat_three_ae` and `square_heat_seven_ae`. Almost every positive tuple of three or seven times, respectively, gives local stability for pairs of nearby polygons of the indicated order. The exponents are 1/3 and 1/4. [HeatSampleOrders](Polygon/HeatSampleOrders.lean) gives interval selection and the general `rank_heat_generic` theorem with 4n−7 times under `RankInput`.
* [SharpHeat](Polygon/SharpHeat.lean) proves `heat_exponent_obstruction` unconditionally for n ≥ 3. For any finite set of fixed positive times, the exponent cannot exceed 1/n, even for two nearby n-gons. This proof does not establish an obstruction for ordered individual eigenvalues.
* [HeatSampleAlmost](Polygon/HeatSampleAlmost.lean) proves generic detection by slicing the limiting secant cone with analytic rows. [HeatSampleFour](Polygon/HeatSampleFour.lean) proves `HeatSample.augment_heat`. Given distinct detecting times, four earlier times yield `LocalConvexHeat` for nearby convex competitors, for every exponent in `Exponent`. The cut estimates in [HeatCutPhysical](Polygon/HeatCutPhysical.lean) are unconditional.
* [HeatSampleGlobal](Polygon/HeatSampleGlobal.lean) and [HeatSampleCount](Polygon/HeatSampleCount.lean) prove the global count. Three additional times suffice to localize an arbitrary convex competitor. The high-order rank remains a separate condition.

## Reproduce the checks

The toolchain and mathlib revision are pinned. Run the commands from this directory with Lean installed through elan.

```sh
lake exe cache get
lake build
lake env lean CheckMain.lean
lake env lean Audit.lean
lake env lean --run Dependencies.lean
lake env lean --run Replay.lean
python checks/hexagon.py
python checks/hexagon_itineraries.py
python checks/arms.py
```

On PowerShell, `./Verify.ps1 -FetchCache -Replay` runs the build, statement, axiom and dependency checks, and kernel replay. The Python cross-check is separate. It only uses the standard library. Omit `-FetchCache` when the dependency cache is already available.

* [Audit.lean](Audit.lean) prints the endpoint types, selected input definitions and axiom dependencies. Read the types before interpreting the axiom reports.
* [Dependencies.lean](Dependencies.lean) checks transitive dependencies through types and proof bodies. In particular, the generic analytic generation proofs use the minimality and quotient theorems. It requires the proof of `hear_near_regular` to use both scan constructions, the recovery of the physical cuts, the wave estimates and the period calculation. The diagnostic lines for the older `block_complete` describe that separate reduction.
* [Replay.lean](Replay.lean) collects the logical declarations of every imported project module. It rejects additional axioms and unexpected unsafe declarations, then replays the declarations into an environment importing mathlib alone. Generated unsafe recursion helpers are counted and excluded. The program compares each rebuilt type with the original.
* [checks/hexagon.py](checks/hexagon.py) reconstructs the six hexagon blocks and inverse witnesses. The checked-in matrices are verified by Lean with kernel evaluation. The Python enumeration is an independent reproducibility check. [OrbitHexGraded](Polygon/OrbitHexGraded.lean) identifies the specialized geometric entries with the certified tables.
* [Verification.txt](Verification.txt) records the executed checks for this snapshot.

## Authorship and scope

The reference article is by Xiyu Hu. This research code and its documentation were generated with AI assistance. The proofs should be evaluated by their statements, dependencies and repeatable checks. The correspondence concerns the main conclusions. Some auxiliary statements in the text are replaced by other arguments in Lean.
