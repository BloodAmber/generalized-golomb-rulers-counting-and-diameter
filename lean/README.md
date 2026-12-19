# Lean 4 verification scope

[Research overview](../README.md) · [Rebuild instructions](#reproduce-the-checks) · [Part II entry points](#part-ii-entry-points)

[MainResults](MainResults.lean) imports the entire local proof graph. It prints selected theorem types and audits the axioms of 35 main declarations. [Compiler output](main-results.txt) records the types and axiom lists for this entry point. To reproduce it from the sources, use the pinned toolchain described below and run `python lean/rebuild.py PATH_TO_MATHLIB MainResults` from the repository root. The full command without a module argument also discovers any new modules that have yet to be imported.

The current verification combined an isolated source rebuild and subsequent checks using those freshly built dependencies. Each additional batch checked the source hashes of its reused modules. All 450 local sources are reachable from MainResults. The audit accepts only `propext`, `Classical.choice` and `Quot.sound` in the printed axiom lists. Axiom checks concern the formal statements. They cannot establish priority or guarantee that informal formulations match every definition.

## Main statements and limits of verification

| Statement | Lean entry point |
| --- | --- |
| 1. Logarithmic enumeration in a fixed interval | [RulerInterval.linear_count](LinearCount.lean), [log_remainder](IntervalRemainder.lean) |
| 2. Number of gaps and empirical windows | [RulerInterval.gap_probability and window_probability](IntervalProbability.lean), [window_identity](WindowIdentity.lean), [orthant_probability](NonnegativeTest.lean). The [growing-window extension](GrowingInterval.lean) allows varying discrete tests. [IntervalMarginal](IntervalMarginal.lean) proves marginal TV convergence. [IntervalCoarse](IntervalCoarse.lean) controls empirical TV after a fixed finite classification. [FullEvent](FullEvent.lean) controls all one-gap events simultaneously. [TripleSupport](TripleSupport.lean) proves uniform separation of the full empirical triple law. |
| 3. Counting optimal LM rulers modulo translation and reflection | [Marks.optimal_ruler_count](PointCount.lean) |
| 4. Total variation for growing windows of optimal LM rulers | [Marks.uniform_ruler_windows](OrientationRule.lean), [Marks.distant_past_windows](PastLimit.lean) |
| 5. Eventual exact diameter for superlinear capacities | [Superlinear.diameter_formula](PowerMarks.lean) |
| 6. Enumeration at full superlinear layers | [Superlinear.full_layer_count](PowerMarks.lean), [Sharpness.sharp_rejection](SharpRejection.lean) |

The table tracks conclusions. The window statements use explicit test inequalities or total variation as indicated. The formalization does not check every intermediate assertion in the manuscripts. The [sublinear note](../paper/diameter/sublinear.md) has a separate proof of its main theorem in [Sublinear.diameter_asymptotic](SublinearAsymptotic.lean). [SublinearDensity](SublinearDensity.lean) proves the exact discrete marginals, symmetry, support and strip bounds. [SublinearTruncation](SublinearTruncation.lean) proves the retained row bounds. [SublinearMix](SublinearMix.lean) gives uniform window mixing. [SublinearAllWindows](SublinearAllWindows.lean) proves an explicit upper tail for Boolean window counts. [SublinearThroughTwo](SublinearThroughTwo.lean) gives a joint failure probability at most $3/K^4$ for every distance through $2K$ under the stated growth, truncation and sample size hypotheses. [SublinearBounded](SublinearBounded.lean) extends the finite tail bound to window statistics in $[0,1]$. [SublinearAllDistances](SublinearAllDistances.lean) proves a joint failure probability at most $4/K^4$ over all positive distances for sufficiently large $K$ under the sampling hypotheses. [SublinearConstruction](SublinearConstruction.lean) gives a valid gap list with an explicit diameter bound at each sufficiently large grid size. [SublinearPrice](SublinearPrice.lean) supplies the matching lower bound. [SublinearMinimum](SublinearMinimum.lean) defines the minimum over normalized point sets with $n-1$ gaps and proves eventual attainment. [SublinearAsymptotic](SublinearAsymptotic.lean) proves convergence of the diameter ratio to one for $1-10^{-9}\le p\le1$. Rebuild this dependency chain with `python lean/rebuild.py PATH_TO_MATHLIB SublinearAsymptotic`.

[InventoryJoint](InventoryJoint.lean) proves the joint hypergeometric formula for complementary pairs by insertion, with feasibility checked in [PoolBounds](PoolBounds.lean). [PoolGrowth](PoolGrowth.lean) bounds the remaining population uniformly on the selected interval. [JointLower](JointLower.lean) proves the finite exponential lower bound under explicit parameter inequalities. [JointExcess](JointExcess.lean) proves that the specified counts force excess at the target distance. [JointRate](JointRate.lean) uses [BandUpper](BandUpper.lean) and [JointParameters](JointParameters.lean) to obtain the asymptotic estimate. In [SharpRejection](SharpRejection.lean), `sharp_rejection_joint` uses this bound while `sharp_rejection` uses the insertion comparison. Run `python lean/rebuild.py PATH_TO_MATHLIB SharpRejection` to check both proofs.

## Reproduce the checks

Use Lean 4.19.0, Python 3 and a separate [Mathlib v4.19.0 checkout](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). In that checkout run `lake exe cache get` to populate the dependencies. Then run this from the repository root.

```sh
python lean/rebuild.py /path/to/mathlib4
```

The script checks the pinned Git revisions and tracked edits, compiles the project modules into an empty temporary directory, and checks the reported dependencies of the selected `#print axioms` declarations against `propext`, `Classical.choice` and `Quot.sound`. It relies on the installed compiler and Mathlib build artifacts. To check a subset, append module names such as `InventoryBridge ExactRuler`. The standalone files Greedy, ShortMass and TwoCandidates also work with Lean alone.

## Proof guides by topic

### Finite counting

[ShortTotal](ShortTotal.lean) and [ShortOrbit](ShortOrbit.lean) give the [exact finite sums](../paper/counting/exact-transfer.md). [ShortWitness](ShortWitness.lean) bounds the minimum search. [ShortSpan](ShortSpan.lean) proves the simplified formula conditional on the greedy layer being nonempty and $K\ge3$.

### Linear counting and window laws

[PointCount](PointCount.lean) proves the asymptotic count in Theorem 3 for normalized point sets modulo reflection, with explicit error at most $120m^{37/40}$. See the [proof guide](attainment.md) for definitions and intermediate estimates. [OrientationRule](OrientationRule.lean) proves both TV limits in Theorem 4 for an arbitrary representative from each optimal point-set reflection class. The [rounded-chain proof](rounding.md) gives a direct integral comparison. [IntervalCount](IntervalCount.lean) proves Theorem 1 for linear-multiplicity rulers, including all translates in the interval. [LinearCount](LinearCount.lean) proves Theorem 1 for all power-saving errors around a linear capacity. See the [upper bound](interval.md) and the [truncated-chain proof](linear-lower.md). [GapLimit](GapLimit.lean) proves the gap-count assertion of Theorem 2. [IntervalProbability](IntervalProbability.lean) proves convergence and exponential concentration for each fixed bounded continuous window test. See the [proof guide](windows.md).

[Exponential](Exponential.lean) proves [concentration of empirical averages](../paper/statistics/empirical.md) at any fixed tolerance. [Typical](Typical.lean) gives an explicit tolerance tending to zero. Both compare to the exact rounded path law. [ChainSeed](ChainSeed.lean) constructs the continuous comparison law. [SeedStep](SeedStep.lean) verifies its cell probabilities at every resolution and proves exponential concentration for fixed bounded continuous tests via [ChainForecast](ChainForecast.lean).

The [empirical TV transition](../paper/statistics/window-transition.md) combines [FullEvent](FullEvent.lean), [PairProbability](PairProbability.lean) and [LongSupport](LongSupport.lean). The pair distance includes one extra state for all windows outside the rounded grid. The longer-window statement uses a separating event with empirical probability one, uniformly in the length.

[PairPoisson](PairPoisson.lean), theorem **RulerInterval.Pairs.poisson_tv**, proves the [Poisson law for counts of adjacent gap pairs](../paper/statistics/pair-occupancy.md). [PairIndex](PairIndex.lean) checks the order of the two gaps and both endpoints. Rebuild the entire dependency chain with `python lean/rebuild.py PATH_TO_MATHLIB PairIndex`.

[WindowTransition](WindowTransition.lean) proves one exceptional fraction bound simultaneously for all positive window lengths. [PairSup](PairSup.lean) identifies the critical distance with the supremum over all events, including windows outside the grid.

### Power-law diameter and enumeration

[Part III](superlinear.md) is proved in [PowerMarks](PowerMarks.lean). It covers eventual exact diameter and full-layer enumeration for normalized point sets, with relative error at most $\exp(-a K^p)$ for some $a>0$. [SharpRejection](SharpRejection.lean) gives the matching lower bound, proving that the logarithm of the rejected fraction has magnitude $\Theta(K^p)$.

The [finite grid bounds](../paper/diameter/grid-program.md) use [CellSandwich](CellSandwich.lean) for compression and expansion and [CellSpan](CellSpan.lean) for minimum diameter.

The [power-law diameter formula](../paper/diameter/grid-constant.md) uses [CellConstant](CellConstant.lean) for the normalized limit and [CellPrecision](CellPrecision.lean) for the two-sided relative approximation. [CellFinite](CellFinite.lean) removes the redundant distance constraints.

[CellStability](CellStability.lean) proves the [explicit logarithmic modulus](../paper/diameter/grid-stability.md) for the power-law constant.

[CellZero](CellZero.lean) proves the [small-exponent limit](../paper/diameter/grid-zero.md). [CellPowerBound](CellPowerBound.lean) gives explicit global bounds.

[CellOne](CellOne.lean) and [CellStrict](CellStrict.lean) prove the [single-grid and two-grid bounds](../paper/diameter/grid-mixture.md).

[CellFirstOrder](CellFirstOrder.lean) proves the [first correction at zero](../paper/diameter/grid-first-order.md) via [CellLogBounds](CellLogBounds.lean).

[CellLinearError](CellLinearError.lean) proves the [linear remainder](../paper/diameter/grid-linear-error.md) for the endpoint expansion. [CellRulers](CellRulers.lean) transfers the leading term to optimal point sets with the order of limits explicit.

[ShiftLower](ShiftLower.lean) retains the distance dependence in the second moment. [ShiftSecond](ShiftSecond.lean) proves the explicit [remainder bound](../paper/diameter/grid-second-order.md) and its eventual form for every threshold below one half.

## Part II entry points

| Claim | Declaration |
| --- | --- |
| Number of normalized optimal point sets modulo reflection | [Marks.optimal_ruler_count](PointCount.lean) |
| Both moving-window limits with any choice of orientations | [Marks.uniform_ruler_windows](OrientationRule.lean), [Marks.distant_past_windows](PastLimit.lean) |
| Growing-window empirical test, fixed tolerance | [Marks.exponential_windows](Exponential.lean) |
| Continuous law of any fixed positive length, all grid sizes | [Marks.chain_law](SeedStep.lean) |
| Exponential concentration around the continuous forecast | [Marks.continuous_test](SeedStep.lean), [RulerInterval.optimal_orthant](NonnegativeTest.lean) |
| Invariance under a single continuous transition | [Marks.stationary](StationaryChain.lean) |
| Nonempty sample, bijection and exceptional fractions | [Marks.window_probability and Marks.continuous_probability](RulerProbability.lean) |

For the complete dependency chain of these declarations, run `python lean/rebuild.py /path/to/mathlib4 RulerProbability StationaryChain PastLimit NonnegativeTest`. [Revision 1d78d15](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/1d78d1545db8e28836f47140d60cad06ec764fc1/lean) pins an earlier version of the proof sources.


## Counting and probability

| Modules | Checked result | Related results |
| --- | --- | --- |
| [Saturation](Saturation.lean), [Adjacency](Adjacency.lean), [ExactRuler](ExactRuler.lean) | Exact adjacency product for inventory words and decomposition into accepted and rejected words. When the accepted set is nonempty it gives precisely the minimizing gap lists. | LM nonemptiness is proved in [Attainment](Attainment.lean) for large sizes. [PowerMarks](PowerMarks.lean) covers superlinear powers. |
| [LastExit](LastExit.lean), [TourBEST](TourBEST.lean), [LMBEST](LMBEST.lean) | Fixed-first-edge BEST, exit-list counts and the exact fraction of routings that give a readable circuit for each fixed square pairing in Part II. | The [combined proof](attainment.md) uses the averaged circuit bound. |
| [LMGraph](LMGraph.lean), [LMCounts](LMCounts.lean), [TourHits](TourHits.lean) and [supporting proofs](tour-hits.md) | The concrete arc inventory, block model and finite joint bound on single circuits with many hits, including label multiplicities and both falling-factorial losses. | See the [strict mass and probability bounds](tour-hits.md). The [combined estimate](AboveShort.lean) covers every distance from $K+4+U$ onward at explicit scales. The [short range and combination](attainment.md) are also checked. |
| [Concentration](Concentration.lean) | Finite conditional exponential tail estimates. | [WindowTail](WindowTail.lean) and [InventoryTail](InventoryTail.lean) handle both the truncated chain in Part I and exact inventories in Part III. |
| [WindowTV](WindowTV.lean), [Mixing](Mixing.lean), [RulerEntropy](RulerEntropy.lean) | Finite KL chain rule, Pinsker inequality, mixing, and a discrete conditional window bound for every nonempty family attaining the greedy diameter under the distance constraints. | The [rounded-chain comparison](rounding.md) completes this step. |
| [Scaling](Scaling.lean), [WordMass](WordMass.lean), [BinomialMode](BinomialMode.lean), [Inventory](Inventory.lean), [InventoryCount](InventoryCount.lean), [InventoryBridge](InventoryBridge.lean) | Symmetric scaling, stationary word probabilities and [a finite transfer inequality](transfer.md) allowing zero multiplicities. | [SuperlinearMain](SuperlinearMain.lean) completes the application with a direct append argument for small layers. |

The [point-set proof](attainment.md) uses a minimum coordinate of zero to fix translations. The Python experiments are separate finite tests.

## [Single-circuit probability](../paper/counting/single-circuit.md)

The end-to-end finite statement [AllLayers.relative_error](CircuitEstimate.lean) concerns the actual sample space of square pairings and vertex routings in [LMGraph](LMGraph.lean). It gives an explicit bound on the relative error for every layer, with no hypotheses about graph regularity or concentration. [AllLayers.sharp_uniform](LayerMirror.lean) gives the lower bound $3/(4s)$.

* [TreeIndicator](TreeIndicator.lean) and [MatrixTrees](MatrixTrees.lean) prove the rooted determinant formula. [AveragedTree](AveragedTree.lean), [GridAverage](GridAverage.lean) and [SingleCircuit](SingleCircuit.lean) remove the random pairings by determinant averaging.
* [ThresholdSpectrum](ThresholdSpectrum.lean), [TreeDerivative](TreeDerivative.lean), [ParityProduct](ParityProduct.lean) and [FullLayer](FullLayer.lean) evaluate the full layer from the characteristic polynomial.
* [PartialTrees](PartialTrees.lean), [LayerRows](LayerRows.lean), [LayerDet](LayerDet.lean), [LayerRatio](LayerRatio.lean) and [AllLayers](AllLayers.lean) give the exact recurrence including the middle case. The matrix definitions in the first two files agree by definitional equality.

[GridCircuit](GridCircuit.lean) proves the cofactor formula for a balanced finite simple digraph with positive degrees and any rectangle partition. [PartitionLaw](PartitionLaw.lean) proves partition independence and the explicit error bound for the threshold graph, including partitions in which the root loop shares its label with other arcs. [Peak](Peak.lean) proves the location of the maximum and an explicit logarithmic estimate. [ArbitraryTail](ArbitraryTail.lean) proves the uniform superpolynomial joint bound and the limit in Section 4 for the Part II block experiment.

## [Greedy.lean](Greedy.lean)

The input is a list of positive gaps. The function `segSums` lists sums of all nonempty contiguous segments with multiplicity. These are the differences of the corresponding partial sums. Theorems `greedy_lower_bound_of_segSums` and `greedy_eq_iff_perm_of_segSums` prove the diameter lower bound and characterize equality under arbitrary distance capacities. Theorems `lm_ruler_lower_bound` and `lm_ruler_eq_iff_perm` specialize this to the explicit cubic expression and inventory in [Part II](../paper/counting/optimal.md). The exact excess identity gives the sum of the two nonnegative penalties for unused cheap gaps and gaps above the cutoff.

## [ShortMass.lean](ShortMass.lean)

Theorem `RulerMass.short_mass` proves the finite weighted pair-plus-triple inequality in [Part III, Section 4](../paper/diameter/superlinear.md) in a denominator-cleared form. For its application take L to list the occupied letters once, a to vanish elsewhere and peak to bound a. Use a common integer scaling of the normalized rational weights h from Section 2 via the rational ratios $a_i/A=h_{T-i}-h_{T-i-1}$, with $h_0=0$. The two masses are homogeneous of degree two. D clears the remaining middle-letter denominators. The hypothesis clearDenom specifies the triple contribution r for each middle letter after that multiplication.

For d = T + u, the pair term uses x > u. In a triple the last letter is d − x − y. The restrictions x + y ≥ T and x ≤ u enforce the two adjacent-sum constraints. The program checks the algebraic inequality on lists of natural weights. The interpretation in terms of stationary paths and the normalization argument are in the manuscript.

## [TwoCandidates.lean](TwoCandidates.lean)

Theorem `RulerLong.at_most_two` proves the deterministic packing bound used in the long-distance estimates in all three parts. If partial sums are strictly increasing and every two-gap sum is at least T, the list of earlier marks compatible with a new gap in an interval of width less than T has length at most two.

## Long distances in Part II

[AllLong](AllLong.lean) proves the following bound for the actual gap list in [Part II](../paper/counting/optimal.md). Fix a block pairing with at most $M$ parallel arcs per ordered pair, and let $D>K+1$. With uniform local routings, the probability of a readable circuit with **any** distance $d\ge D$ occurring at least $d$ times is at most

$$
2\exp\left(-D+(e-1)2M|V|(1+\log K)\right).
$$

[LMLong](LMLong.lean) proves the single-distance estimate. [ExpUnion](ExpUnion.lean) selects one witness per violating sample and sums the resulting finite geometric bound. No cutoff on the diameter is needed.

* [ExitExposure](ExitExposure.lean) swaps two unused exits of the same source. [ExitMean](ExitMean.lean) derives the conditional mean on the actual prefix fibers. [ExitBudget](ExitBudget.lean) includes walks that stop early. [ExitTail](ExitTail.lean) applies the exponential supermartingale to these histories.
* [ExitLetters](ExitLetters.lean) and [DistanceEdges](DistanceEdges.lean) bound the number of eligible exits by $2M$. [SegmentEnd](SegmentEnd.lean) counts the new contiguous sums when one letter is appended. [LongTail](LongTail.lean) identifies this count with the adapted hits and bounds the original count by including the final return.
* [ReadEvent](ReadEvent.lean) reads the source weights in orbit order. [CircuitEvent](CircuitEvent.lean) injects violating single circuits into violating exit lists. In this proof every outgoing order is random. Successful lists starting with the specified edge form a subset, and the total number of lists equals the number of all routings. The bound is on a joint event before conditioning on success. It does not require a lower bound on success for each pairing.

### Removing the multiplicity cap and conditioning

[Switching](Switching.lean) proves a factorial tail for a uniform color-preserving permutation. For a row of size $a$ and a column of size $b$ in a class of size at least $ab$, let $H_k$ count permutations with at least $k$ row-to-column hits. For $k\ge1$, swap a hit with a position outside both the row and the column preimage. There are at least $(k+1)(a-1)(b-1)$ choices above level $k$, and at most $(a-1)(b-1)$ reverse choices at or above level $k$. If $H_{k+1}>0$ the common factor is positive. Thus $(k+1)H_{k+1}\le H_k$. The first step uses $H_1\le H_0$.

[CellGeometry](CellGeometry.lean) proves the class-size condition by crossing two arcs in a rectangle. [AveragedLong](AveragedLong.lean) adds the exceptional probability $|V|^2/(M+1)!$ to the fixed-pairing bound, averaging over all pairings before conditioning.

For $4\le K$, $0\le t\le K$, $\log K\ge30$ and integer $D\ge20K(\log K)^2$, [PolynomialLong](PolynomialLong.lean) uses $M=\lceil2\log K\rceil$ to obtain $6/K^4$ for the joint event. [ConditionalLong](ConditionalLong.lean) uses the single-circuit lower bound to obtain $12/K^2$ for the conditional probability. This holds for every choice of the block parameters in the Part II graph. It concerns the distribution of experiments conditioned on a readable circuit. It does not assert uniformity over distinct gap lists.
