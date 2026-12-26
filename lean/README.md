# Lean 4 proofs

[Research overview](../README.md) · [Module map](#module-map) · [Rebuild instructions](#reproduce-the-checks) · [Part II entry points](#part-ii-entry-points)

[Problem5](Problem5.lean) is the counting entry point. Run `python lean/rebuild.py PATH_TO_MATHLIB Problem5` to compile its local dependencies and inspect 44 theorem statements and axiom lists. In particular, `LMTransfer.exact_minimum` fixes the number of marks, while `RulerInterval.Relative.exact_all_minimum` allows all sizes at the same diameter.

[MainResults](MainResults.lean) prints selected theorem types and audits their axiom dependencies. To display the types and axiom lists, use the pinned toolchain described below and run `python lean/rebuild.py PATH_TO_MATHLIB MainResults` from the repository root. The full command without a module argument also discovers any new modules that have yet to be imported.

[JointProfile](Counting/Relative/JointProfile.lean) and [JointDifference](Counting/Relative/JointDifference.lean) give a weighted violation generating function with shifted autocorrelation and common-start tests for arbitrary thresholds.

The exact sieve uses [JointCell](Counting/Relative/JointCell.lean) and [JointPacking](Counting/Relative/JointPacking.lean) to bound the number of violations. [JointVisit](Counting/Relative/JointVisit.lean) evaluates intersections and [JointExact](Counting/Relative/JointExact.lean) gives the exact sum for every prescribed span, with a specialized inventory recurrence at the greedy span. [JointInterval](Counting/Relative/JointInterval.lean) sums over translations. [JointMirror](Counting/Relative/JointMirror.lean) and [JointCache](Counting/Relative/JointCache.lean) handle palindromes and replacement across the reflection axis. [JointSpace](Counting/Relative/JointSpace.lean) and [JointAggregate](Counting/Relative/JointAggregate.lean) bound the possible states. In particular, `reach_iff` identifies projected paths of length at most m with positive gap words, and `reach_live` puts every passing path in the state space used for the bound. The memoized bit-cost argument is in the [paper](../paper/counting/exact-transfer.md#exact-counting-by-sparse-inclusion-exclusion).

The [relative formulas](Counting/Relative/Transfer.lean) use the same recursion with a variable distance horizon. See [interval](Counting/Relative/IntervalRelative.lean) and [optimal](Counting/Relative/OptimalRelative.lean) for error bounds, and [StateBudget](Counting/Relative/StateBudget.lean) for the finite encoding of legal states.

[SpanOrbits](Counting/Relative/SpanOrbits.lean) counts reflection classes at a fixed greedy span without prescribing the number of marks.
[SpanUniform](Counting/Relative/SpanUniform.lean) extends the relative estimate to every sufficiently large integer span.
[FineCompare](Counting/Relative/FineCompare.lean) compares each span near the interval end with the total count. [FineDirected](Counting/Relative/FineDirected.lean) and [FineOrbits](Counting/Relative/FineOrbits.lean) transfer the adaptive estimate to all these spans simultaneously. [FineSpanThird](Counting/Relative/FineSpanThird.lean) proves the uniform third term and its specialization to every sufficiently large integer span.
[SparseBridge](Counting/Relative/SparseBridge.lean) bounds the log difference between interval and directed span counts by $o(K/\log K)$ at the endpoint using a sparse interior block.

[BlockSlope](Counting/Relative/BlockSlope.lean) controls the log difference using local subset records. [BlockRatios](Counting/Relative/BlockRatios.lean) extends both relative estimates for the same table to $1\le n-S\le K^3/(4\log^3 K)$, summed over sizes.

[FineJointUniform](Counting/Relative/FineJointUniform.lean) gives joint span and size counts and point probabilities on compact subsets of positive deficits. [EdgeCompact](Counting/Relative/EdgeCompact.lean) covers arbitrary compact ranges under the feasibility test of [EdgeMinimum](Counting/Relative/EdgeMinimum.lean). [EdgeMaximum](Counting/Relative/EdgeMaximum.lean) gives the limiting coefficient at the maximum interval size. [EdgeJoint](Counting/Relative/EdgeJoint.lean) combines the closed-set upper bound with the [all-span lower bound](Counting/Relative/EdgeLower.lean) at zero. [FineSizeRatio](Counting/Relative/FineSizeRatio.lean) gives the preliminary bound from the total excess. [FineTiltRatio](Counting/Relative/FineTiltRatio.lean) removes the rate function from that horizon. [FineSpanLaw](Counting/Relative/FineSpanLaw.lean), [FineSpanClosed](Counting/Relative/FineSpanClosed.lean) and [FineSpanOpen](Counting/Relative/FineSpanOpen.lean) cover normalization and the two conditional large deviation bounds.

[FineTiltTail](Counting/Relative/FineTiltTail.lean) bounds the absolute excess for a prescribed gap count $m$ and span $S$. For parameters in [TiltRange](Counting/Relative/FineTiltTargets.lean), $S\le n\le K^4$ and $H\ge 2RK$, put $t=(c-1)\log K$ and let $P$ denote `tiltBill K R c n`. Then

For adaptive joint enumeration, [FineGrid](Counting/Relative/FineGrid.lean) uses a finite rational grid. [FineGridFormula](Counting/Relative/FineGridFormula.lean) proves the finite search equivalence, bounds the number of weights and verifies the expanded rate formula. [FineCellTest](Counting/Relative/FineCellTest.lean) and [FineCellPass](Counting/Relative/FineCellPass.lean) prove safety and eventual acceptance. [FineCellStop](Counting/Relative/FineCellStop.lean), [FineCellRatio](Counting/Relative/FineCellRatio.lean) and [FineCellTables](Counting/Relative/FineCellTables.lean) give the individual bounds. [FineSharedStop](Counting/Relative/FineSharedStop.lean) takes the maximum and proves monotonicity of truncated counts. [FineSharedRatio](Counting/Relative/FineSharedRatio.lean) combines the cumulative table bound with both relative errors at every horizon from that maximum onward. Use the proof of `exact_reading` for exact margins. The theorem also accepts uniformly accurate estimates. In these files the index $r$ means $k-2$ for $k$ marks.

$$
T_H(m,S)-N(m,S)\le (m+1)(RK+1)\exp\left(P-tm+\frac{m}{(\log K)^2}-\frac{H\log K}{6}\right).
$$

The [row estimate](Counting/Relative/FineTiltRow.lean) holds for each legal suffix. The [tree argument](Counting/Relative/FineTiltCapital.lean) multiplies the weight at depth $j$ by $\exp(tj)$, so the comparison at the leaves subtracts $tm$ in the exponent. [FineTiltCost](Counting/Relative/FineTiltCost.lean) retains the term $-tm$ in the cost. [FineTiltUniform](Counting/Relative/FineTiltUniform.lean) optimizes the resulting bound along convergent deficit sequences and uses compactness for uniformity. Optimality of the resulting horizon remains open.
[SpanDifference](Counting/Relative/SpanDifference.lean) relates exact span counts to second differences of interval counts.
[MirrorCount](Counting/Relative/MirrorCount.lean) proves the two-term logarithmic estimate for reflection-fixed rulers and bounds their fraction among oriented rulers.
[MirrorEquivalent](Counting/Relative/MirrorEquivalent.lean) proves the relative estimate for a two-ended recurrence on this subfamily. [MirrorCross](Counting/Relative/MirrorCross.lean) controls pairs crossing the axis and [MirrorCache](Counting/Relative/MirrorCache.lean) proves that equal half-word states admit identical completions.

[JointRate](Counting/Relative/JointRate.lean), [JointRow](Counting/Relative/JointRow.lean) and [JointTail](Counting/Relative/JointTail.lean) bound simultaneous violations. [JointSieve](Counting/Relative/JointSieve.lean) proves a general truncation inequality. [JointFinite](Counting/Relative/JointFinite.lean) and [JointLimit](Counting/Relative/JointLimit.lean) derive the explicit relative error. [JointWalk](Counting/Relative/JointWalk.lean) projects to selected counters. [JointTotal](Counting/Relative/JointTotal.lean) gives the integer sum and ratio limit, and [JointBudget](Counting/Relative/JointBudget.lean) bounds the ambient codes. [JointState](Counting/Relative/JointState.lean) verifies the state invariant, injective encoding, aggregate state bound and error for the integer sum. The bit-operation estimate for memoization is in the paper.

[ShorterOptimal](Counting/Relative/ShorterOptimal.lean) gives the smaller horizon for fixed-size minimizers, including the subexponential state bound. The proof combines [two choices](Counting/Relative/TwoChoices.lean), [the tilted counting tree](Counting/Relative/TiltTree.lean) and [the finite error estimate](Counting/Relative/TiltTail.lean).

For adaptive interval truncation, [FineTotal](Counting/Relative/FineTotal.lean) bounds the excess uniformly in the horizon. [FineTest](Counting/Relative/FineTest.lean) and [FineMargin](Counting/Relative/FineMargin.lean) prove reliability and eventual acceptance. [FineChoose](Counting/Relative/FineChoose.lean) and [FineBudget](Counting/Relative/FineBudget.lean) give the relative error and state bounds for the first accepted horizon, including margins computed to absolute error at most one. [FineTables](Counting/Relative/FineTables.lean) bounds the sum of table budgets including three polynomial indices and proves convergence of the count ratio to one. The numerical implementation of this tolerance is outside the formalization.

[IntervalTotal](Counting/Relative/IntervalTotal.lean) and [SpanTotal](Counting/Relative/SpanTotal.lean) handle the two counts without a prescribed inventory. The [candidate bound](Counting/Relative/TargetBound.lean) and [weighted row](Counting/Relative/IntervalTilt.lean) control overlapping pairs. See [IntervalDepth](Counting/Relative/IntervalDepth.lean) for the state budget.

[Saturation](Counting/Relative/Saturation.lean) proves the weighted tail `deficit_tail` and the unweighted bound `saturation` for unused short-distance capacity in interval rulers.

[GapLaw](Counting/Relative/GapLaw.lean) gives simultaneous concentration for the length and the empirical distribution of individual gaps. [LengthTail](Counting/Relative/LengthTail.lean) proves a lower-tail inequality for every threshold. [GapEvents](Counting/Relative/GapEvents.lean) handles all finite events, including events chosen after observing the ruler.

[ActivityLaw](Counting/Relative/ActivityLaw.lean) proves a uniform relative bound for the mark-count generating polynomial using [ActivityTransfer](Counting/Relative/ActivityTransfer.lean). [ActivityExterior](Counting/Relative/ActivityExterior.lean) extends nonvanishing to arbitrarily large radii in the same angular range. Run the rebuild script with module ActivityExterior to check both results.

## Module map

Begin with the theorem table below or choose a topic. The directory names give import paths. The mathematical namespaces and theorem names are unchanged.

| Topic | Modules and reading order |
| --- | --- |
| [Foundations](Foundations) | [Gap sequences](Foundations/Greedy.lean), [segment sums](Foundations/Saturation.lean), [point sets](Foundations/PointSets.lean) and shared finite bounds |
| [Counting](Counting) | [Exact recurrences](Counting/Exact), [relative enumeration](Counting/Relative), [interval estimates](Counting/Interval), [lower bounds](Counting/LowerBounds), [optimal rulers](Counting/Optimal), [inventories](Counting/Inventory) and [complement pairs](Counting/Complements) |
| [Probability](Probability) | [Euler tours](Probability/Euler), [circuit probabilities](Probability/Circuits), [paths](Probability/Paths), [concentration](Probability/Concentration), [Markov chains](Probability/Markov), [windows](Probability/Windows) and [pair statistics](Probability/Pairs) |
| [Diameter](Diameter) | [Linear](Diameter/Linear), [sublinear](Diameter/Sublinear) and [sublinear bounds](Diameter/SublinearBounds), [superlinear](Diameter/Superlinear), [scaling](Diameter/Scaling), [rejection](Diameter/Rejection), [grid programs](Diameter/Grid), [constructions](Diameter/Construction) and [small exponents](Diameter/SmallExponent) |
| [Reading guides](Guides) | [Interval bounds](Guides/interval.md), [lower bounds](Guides/linear-lower.md), [windows](Guides/windows.md), [rounding](Guides/rounding.md), [attainment](Guides/attainment.md), [joint hits](Guides/tour-hits.md), [inventory transfer](Guides/transfer.md) and [Part III](Guides/superlinear.md) |

For example, `import Counting.Exact.ShortTotal` exposes the theorem `LMTransfer.interval_count`. The audit accepts only `propext`, `Classical.choice` and `Quot.sound` in the printed axiom lists. This checks formal statements, not priority or correspondence with every sentence of the papers.

## Main statements and limits of verification

| Statement | Lean entry point |
| --- | --- |
| Maximum size and the count, Section 15 | [maximum_limit](Counting/LowerBounds/CriticalMaximum.lean), [distance_probability and distance_concentration](Counting/LowerBounds/CriticalDistance.lean), [intrinsic_count](Counting/LowerBounds/CriticalUniversal.lean) |
| Weighted enumeration, Section 16 | [pressure_limit](Counting/LowerBounds/CriticalPressure.lean), [slope_limit](Counting/LowerBounds/CriticalMean.lean), [mean_limit and response](Counting/LowerBounds/CriticalResponse.lean), [relative_ratio](Counting/LowerBounds/CriticalRatio.lean), [fixed_weight](Counting/LowerBounds/CriticalFugacity.lean) |
| Large deviations, Section 14 | [large_deviations, compact_rate and speed](Counting/LowerBounds/CriticalLDP.lean), [closed_upper](Counting/LowerBounds/CriticalClosed.lean), [open_lower](Counting/LowerBounds/CriticalOpen.lean), [typical](Counting/LowerBounds/CriticalTypical.lean) |
| Critical local counts, Section 14 | [positive_fixed](Counting/LowerBounds/CriticalPositive.lean), [fixed_limit](Counting/LowerBounds/CriticalFixed.lean), [point_probability](Counting/LowerBounds/CriticalPoint.lean) |
| Exact coefficient for all real perturbations, Section 13 | [Critical.coefficient](Counting/LowerBounds/CriticalLimit.lean), [finite construction](Counting/LowerBounds/CriticalConstruct.lean), [change of scale](Counting/LowerBounds/CriticalLift.lean) |
| Critical perturbations, Section 13 | [Critical.upper and Profile.tilt](Counting/Interval/CriticalUpper.lean), [rounded_profile and Profile.loss](Counting/Interval/CriticalSharp.lean) |
| Stability at prescribed size, Section 12 | [Deletion.universal_fixed and universal_point](Counting/LowerBounds/DeletionLocal.lean), [universal_concentration](Counting/LowerBounds/DeletionConcentration.lean), [slice comparison](Counting/LowerBounds/DeletionSlice.lean) |
| Prescribed size and concentration, Section 12 | [MarkTilt.fixed_marks and point_probability](Counting/Interval/MarkTiltCount.lean), [typical](Counting/Interval/MarkTiltTypical.lean), [deviations](Counting/Interval/MarkTiltTail.lean), [positive count](Counting/LowerBounds/LayerLocalPositive.lean), [fixed-size construction](Counting/LowerBounds/LayerApply.lean) |
| Stability of the third coefficient, Section 11 | [Deletion.stable_third_term](Counting/LowerBounds/DeletionThird.lean), [logarithmic comparison](Counting/LowerBounds/DeletionRate.lean), [finite comparison](Counting/LowerBounds/DeletionCompare.lean), [deletion step](Counting/LowerBounds/DeletionStep.lean) |
| LM interval counts, third coefficient | [Scale.count_third_term](Counting/LowerBounds/LayerThird.lean), [fixed grid](Counting/LowerBounds/LayerLiminf.lean), [integer construction](Counting/LowerBounds/LayerApply.lean), [Basel approximation](Counting/LowerBounds/LayerBasel.lean) |
| Preliminary third-term bounds | [Soft.third_bounds](Counting/Interval/SoftRemainder.lean), [Soft.curve_sum](Counting/Interval/SoftBasel.lean), [Soft.upper](Counting/Interval/SoftUpper.lean), [RulerInterval.Blend.third_order](Counting/LowerBounds/BlendScale.lean), [finite parameters](Counting/LowerBounds/BlendParameters.lean), [stationary entropy](Counting/LowerBounds/ShannonCount.lean) |
| Symmetric thresholds, Section 9 | [Moments](Counting/LowerBounds/LayerMoments.lean), [entropy](Counting/LowerBounds/LayerShellGain.lean), [Tail.optimal](Counting/LowerBounds/LayerOptimal.lean) |
| Finite threshold mixtures, Section 9 | [Profile.variational](Counting/LowerBounds/LayerVariational.lean), [Layers.Profile.finite](Counting/LowerBounds/LayerFinite.lean), [short capacity](Counting/LowerBounds/LayerCapacity.lean), [long tails](Counting/LowerBounds/LayerLongTail.lean), [first failure](Counting/LowerBounds/LayerFirstFailure.lean) |
| 1. Logarithmic enumeration in a fixed interval | [RulerInterval.linear_count](Counting/Interval/LinearCount.lean), [log_remainder](Counting/Interval/IntervalRemainder.lean) |
| 2. Number of gaps and empirical windows | [RulerInterval.gap_probability and window_probability](Probability/Windows/IntervalProbability.lean), [window_identity](Probability/Windows/WindowIdentity.lean), [orthant_probability](Probability/Windows/NonnegativeTest.lean). The [growing-window extension](Probability/Windows/GrowingInterval.lean) allows varying discrete tests. [IntervalMarginal](Probability/Windows/IntervalMarginal.lean) proves marginal TV convergence. [IntervalCoarse](Probability/Windows/IntervalCoarse.lean) controls empirical TV after a fixed finite classification. [FullEvent](Probability/Windows/FullEvent.lean) controls all one-gap events simultaneously. [TripleSupport](Probability/Windows/TripleSupport.lean) proves uniform separation of the full empirical triple law. |
| 3. Counting optimal LM rulers modulo translation and reflection | [Marks.optimal_ruler_count](Counting/Optimal/PointCount.lean) |
| 4. Total variation for growing windows of optimal LM rulers | [Marks.uniform_ruler_windows](Probability/Windows/OrientationRule.lean), [Marks.distant_past_windows](Probability/Windows/PastLimit.lean) |
| 5. Eventual exact diameter for superlinear capacities | [Superlinear.diameter_formula](Diameter/Superlinear/PowerMarks.lean) |
| 6. Enumeration at full superlinear layers | [Superlinear.full_layer_count](Diameter/Superlinear/PowerMarks.lean), [Sharpness.sharp_rejection](Diameter/Rejection/SharpRejection.lean) |

The table tracks conclusions. The window statements use explicit test inequalities or total variation as indicated. The formalization does not check every intermediate assertion in the manuscripts. The [sublinear note](../paper/diameter/sublinear.md) has a separate proof of its main theorem in [Sublinear.diameter_asymptotic](Diameter/SublinearBounds/SublinearAsymptotic.lean). [SublinearDensity](Diameter/Sublinear/SublinearDensity.lean) proves the exact discrete marginals, symmetry, support and strip bounds. [SublinearTruncation](Diameter/Sublinear/SublinearTruncation.lean) proves the retained row bounds. [SublinearMix](Diameter/Sublinear/SublinearMix.lean) gives uniform window mixing. [SublinearAllWindows](Diameter/SublinearBounds/SublinearAllWindows.lean) proves an explicit upper tail for Boolean window counts. [SublinearThroughTwo](Diameter/SublinearBounds/SublinearThroughTwo.lean) gives a joint failure probability at most $3/K^4$ for every distance through $2K$ under the stated growth, truncation and sample size hypotheses. [SublinearBounded](Diameter/Sublinear/SublinearBounded.lean) extends the finite tail bound to window statistics in $[0,1]$. [SublinearAllDistances](Diameter/SublinearBounds/SublinearAllDistances.lean) proves a joint failure probability at most $4/K^4$ over all positive distances for sufficiently large $K$ under the sampling hypotheses. [SublinearConstruction](Diameter/SublinearBounds/SublinearConstruction.lean) gives a valid gap list with an explicit diameter bound at each sufficiently large grid size. [SublinearPrice](Diameter/Sublinear/SublinearPrice.lean) supplies the matching lower bound. [SublinearMinimum](Diameter/SublinearBounds/SublinearMinimum.lean) defines the minimum over normalized point sets with $n-1$ gaps and proves eventual attainment. [SublinearAsymptotic](Diameter/SublinearBounds/SublinearAsymptotic.lean) proves convergence of the diameter ratio to one for $1-10^{-9}\le p\le1$. Rebuild this dependency chain with `python lean/rebuild.py PATH_TO_MATHLIB SublinearAsymptotic`.

[StablePoint](Counting/Complements/StablePoint.lean) bounds the first-test probability on both sides for nonempty proposal families and $1 \le t \le K$. [StableVariance](Counting/Complements/StableVariance.lean) bounds the first two power sums of the residual Bernoulli parameters.

[SteinRelative](Counting/Complements/SteinRelative.lean) defines the approximation from the diagonal product and its derivative. It compares this expression directly with the fraction of passing words. [SteinLimit](Counting/Complements/SteinLimit.lean) proves convergence of their ratio for any sequence of admissible inventories using [SteinStock](Counting/Complements/SteinStock.lean) to prove that the proposal families are nonempty. The argument uses [parameter separation](Counting/Complements/SteinGap.lean), [tilting](Counting/Complements/SteinTilt.lean), [bounded tests](Counting/Complements/SteinTest.lean), the [Stein equation](Counting/Complements/SteinPrefix.lean) and a [Poisson atom bound](Counting/Complements/SteinAtom.lean).

[StableRejection](Counting/Complements/StableRejection.lean) transfers the threshold tail bound to the minimum-ruler count under greedy attainment. The finite exponent and exact mean are checked in [StablePoisson](Counting/Complements/StablePoisson.lean) and [StableInventory](Counting/Complements/StableInventory.lean).

[StableBernoulli](Counting/Complements/StableBernoulli.lean) factors the normalized count over actual admissible words into Bernoulli generating functions. [StableWord](Counting/Complements/StableWord.lean) proves that all roots are nonpositive real numbers. [StableNext](Counting/Complements/StableNext.lean) exhibits a nonreal zero one distance later. All three are imported by MainResults.

[StageLaw](Counting/Complements/StageLaw.lean) proves independence across complementary types for the two orientations jointly, with the self-complementary type included. [StageGenerating](Counting/Complements/StageGenerating.lean) computes the generating function of the full threshold distance under the adjacency law. The local state in [StageBranch](Counting/Complements/StageBranch.lean) includes a temporary overlap count. [RunFormula](Counting/Complements/RunFormula.lean) evaluates each factor by coefficient extraction. [RunBridge](Counting/Complements/RunBridge.lean) identifies the run mixture with the insertion law for every terminal test. [RunRank](Counting/Complements/RunRank.lean) gives the two-product formula directly for the uniform word average in the noncentral case with both letters present.

[FrontLaw](Counting/Complements/FrontLaw.lean) shows that the conditional law of the remaining rows is determined by the free-slot table. [FrontRank](Counting/Complements/FrontRank.lean) gives the cut rank, [FrontStep](Counting/Complements/FrontStep.lean) the one-stage transition and [FrontPGF](Counting/Complements/FrontPGF.lean) the joint generating function without fixed adjacent-pair counts. The prefix implementation of the initial average and its running time are outside the Lean claims.

[RunAdjacent](Counting/Complements/RunAdjacent.lean) proves the exact rank of the two-row test matrix for all admissible permutations of the constructed inventory. [RunJoin](Counting/Complements/RunJoin.lean) bounds the rank of sums over profiles of balanced rooted tables. [RunInside](Counting/Complements/RunInside.lean) charges second contacts to edges left by deletion. [RunTests](Counting/Complements/RunTests.lean) realizes the triangular test matrix on the uniform word law. [FrontCompact](Counting/Complements/FrontCompact.lean) identifies the two directions of each free slot. [FrontExponent](Counting/Complements/FrontExponent.lean) proves the lower and upper bounds on the least uniform early-word degree. [RunFibre](Counting/Complements/RunFibre.lean) counts reconstructions from ordered runs. [PieceTotal](Counting/Complements/PieceTotal.lean) and [PieceAssembly](Counting/Complements/PieceAssembly.lean) transfer the two tests to balanced tables. [PieceRank](Counting/Complements/PieceRank.lean) proves the uniform upper bound and [PieceLower](Counting/Complements/PieceLower.lean) normalizes the adjacent-row tests. [PieceExponent](Counting/Complements/PieceExponent.lean) bounds the least row degree. [PieceSeparation](Counting/Complements/PieceSeparation.lean) compares both degrees from bandwidth eight on.

Section 12 uses [SignedCover](Counting/Complements/SignedCover.lean) for cancellation and [SignedMatching](Counting/Complements/SignedMatching.lean) for the weighted identity and repeated rows or columns. [SignedStep](Counting/Complements/SignedStep.lean) splits off the waiting term from a cofactor expansion and tracks the signs of permutations. [SignedRoot](Counting/Complements/SignedRoot.lean) and [SignedSentinel](Counting/Complements/SignedSentinel.lean) cut a spanning cycle. [SignedWords](Counting/Complements/SignedWords.lean) counts the resulting labeled words. [SignedFibre](Counting/Complements/SignedFibre.lean), [SignedBlocks](Counting/Complements/SignedBlocks.lean) and [SignedFactor](Counting/Complements/SignedFactor.lean) normalize the token orders. [SignedParse](Counting/Complements/SignedParse.lean), [SignedShape](Counting/Complements/SignedShape.lean), [SignedClasses](Counting/Complements/SignedClasses.lean) and [SignedContract](Counting/Complements/SignedContract.lean) give the decomposition and class sum. [SignedLocal](Counting/Complements/SignedLocal.lean) and [SignedHistogram](Counting/Complements/SignedHistogram.lean) recover the distance counts. [SignedLinks](Counting/Complements/SignedLinks.lean), [SignedGuard](Counting/Complements/SignedGuard.lean) and [SignedEdges](Counting/Complements/SignedEdges.lean) implement the edge conditions in [graph_histogram](Counting/Complements/SignedGraph.lean). [SignedBlank](Counting/Complements/SignedBlank.lean) caps large gaps with a separate sentinel. The graph identity assumes a late letter. The all-early append algorithm and combined sentinel optimization remain outside Lean.

[SignedWindow](Counting/Complements/SignedWindow.lean) proves a joint histogram recursion with a bounded list of recent gaps for arbitrary bandwidth. [SignedOptimal](Counting/Complements/SignedOptimal.lean) identifies its minimum-span specialization with the truncated count and transfers the fixed-size ratio limit.

[SignedColor](Counting/Complements/SignedColor.lean) identifies cycle selections with invariant vertex sets avoiding the root. [SignedMatrix](Counting/Complements/SignedMatrix.lean) proves the determinant and permanent formula for any loopless weighted matrix over a commutative ring. [SignedPolynomial](Counting/Complements/SignedPolynomial.lean) assigns a monomial to each allowed arc, then tests the full exponent vector. Its run_histogram theorem counts valid words via uncompressed runs for positive sorted inventories with a late letter and $2h<T$.

For the matrix recurrence, [SignedPermanent](Counting/Complements/SignedPermanent.lean) expands an ordinary row or column. [SignedGrouped](Counting/Complements/SignedGrouped.lean) groups identical choices. [SignedTwo](Counting/Complements/SignedTwo.lean), [SignedReady](Counting/Complements/SignedReady.lean) and [SignedRun](Counting/Complements/SignedRun.lean) prove both matching recursions for loopless matrices. [SignedResidual](Counting/Complements/SignedResidual.lean), [SignedCanonical](Counting/Complements/SignedCanonical.lean) and [SignedState](Counting/Complements/SignedState.lean) compress the remaining permanent and determinant. [SignedAggregate](Counting/Complements/SignedAggregate.lean) allows a finite sum of future colorings. [SignedHide](Counting/Complements/SignedHide.lean) verifies the band labels and [SignedSweep](Counting/Complements/SignedSweep.lean) counts the ambient codes. [SignedContinue](Counting/Complements/SignedContinue.lean) and [SignedRecursive](Counting/Complements/SignedRecursive.lean) connect these identities for a supplied cut. The decoder is a mathematical factorization. End-to-end verification of the compressed algorithm from the graph sum, including its runtime, remains open.

[MaskPath](Counting/Complements/MaskPath.lean) counts ordinary rooted words with a prescribed transition table. [MaskLaw](Counting/Complements/MaskLaw.lean) proves the matrix rank bound and separated test identity for families of balanced row splices. [MaskBlocks](Counting/Complements/MaskBlocks.lean) lifts the rank bound to overlapping triples with fixed pair counts. The [rank-four example](Counting/Complements/MaskExample.lean) is checked in the Lean kernel, including the entries and determinant.

[BandLaw](Counting/Complements/BandLaw.lean) proves independence across separated rows of the joint distance counts. [BandTransport](Counting/Complements/BandTransport.lean) conditions on the early subword. [BandSharp](Counting/Complements/BandSharp.lean) gives the boundary covariance for a four-letter family.

[InventoryJoint](Counting/Complements/InventoryJoint.lean) proves the joint hypergeometric formula for complementary pairs by insertion, with feasibility checked in [PoolBounds](Counting/Complements/PoolBounds.lean). [PoolGrowth](Counting/Complements/PoolGrowth.lean) bounds the remaining population uniformly on the selected interval. [JointLower](Counting/Complements/JointLower.lean) proves the finite exponential lower bound under explicit parameter inequalities. [JointExcess](Counting/Complements/JointExcess.lean) proves that the specified counts force excess at the target distance. [JointRate](Counting/Complements/JointRate.lean) uses [BandUpper](Counting/Complements/BandUpper.lean) and [JointParameters](Counting/Complements/JointParameters.lean) to obtain the asymptotic estimate. In [SharpRejection](Diameter/Rejection/SharpRejection.lean), `sharp_rejection_joint` uses this bound while `sharp_rejection` uses the insertion comparison. Run `python lean/rebuild.py PATH_TO_MATHLIB SharpRejection` to check both proofs.

## Reproduce the checks

Use Lean 4.19.0, Python 3.10+ and a separate [Mathlib v4.19.0 checkout](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). In that checkout run `lake exe cache get` to populate the dependencies. Then run this from the repository root.

```sh
python lean/rebuild.py /path/to/mathlib4
```

The default uses one process. For a parallel build, pass `-j 3` before the Mathlib path. Reduce this number on memory-constrained machines. To check just one statement and its dependencies, specify the dotted module path or its unique final component. Both commands below select the same module.

```sh
python lean/rebuild.py /path/to/mathlib4 Counting.Exact.ShortTotal
python lean/rebuild.py /path/to/mathlib4 ShortTotal
```

The script checks the pinned Git revisions and tracked edits, compiles the project modules into an empty temporary directory, and checks the reported dependencies of the selected `#print axioms` declarations against `propext`, `Classical.choice` and `Quot.sound`. It relies on the installed compiler and Mathlib build artifacts. The standalone files Greedy, ShortMass and TwoCandidates also work with Lean alone.

## Proof guides by topic

### Finite counting

[FirstSpan](Counting/Exact/FirstSpan.lean) proves that the finite search finds the true minimum and returns the fixed-size count. [FirstSpanOrbits](Counting/Relative/FirstSpanOrbits.lean) evaluates the count over all sizes at that same diameter. Both formulas take the gap count alone as input.

[ShortTotal](Counting/Exact/ShortTotal.lean) and [ShortOrbit](Counting/Exact/ShortOrbit.lean) give the [exact finite sums](../paper/counting/exact-transfer.md). [ShortWitness](Counting/Exact/ShortWitness.lean) bounds the minimum search. [ShortSpan](Counting/Exact/ShortSpan.lean) proves the simplified formula conditional on the greedy layer being nonempty and $K\ge3$.

### Linear counting and window laws

[PointCount](Counting/Optimal/PointCount.lean) proves the asymptotic count in Theorem 3 for normalized point sets modulo reflection, with explicit error at most $120m^{37/40}$. See the [proof guide](Guides/attainment.md) for definitions and intermediate estimates. [OrientationRule](Probability/Windows/OrientationRule.lean) proves both TV limits in Theorem 4 for an arbitrary representative from each optimal point-set reflection class. The [rounded-chain proof](Guides/rounding.md) gives a direct integral comparison. [IntervalCount](Counting/Interval/IntervalCount.lean) proves Theorem 1 for linear-multiplicity rulers, including all translates in the interval. [LinearCount](Counting/Interval/LinearCount.lean) proves Theorem 1 for all power-saving errors around a linear capacity. See the [upper bound](Guides/interval.md) and the [truncated-chain proof](Guides/linear-lower.md). [GapLimit](Counting/Interval/GapLimit.lean) proves the gap-count assertion of Theorem 2. [IntervalProbability](Probability/Windows/IntervalProbability.lean) proves convergence and exponential concentration for each fixed bounded continuous window test. See the [proof guide](Guides/windows.md).

[Exponential](Probability/Windows/Exponential.lean) proves [concentration of empirical averages](../paper/statistics/empirical.md) at any fixed tolerance. [Typical](Probability/Windows/Typical.lean) gives an explicit tolerance tending to zero. Both compare to the exact rounded path law. [ChainSeed](Probability/Markov/ChainSeed.lean) constructs the continuous comparison law. [SeedStep](Probability/Markov/SeedStep.lean) verifies its cell probabilities at every resolution and proves exponential concentration for fixed bounded continuous tests via [ChainForecast](Probability/Markov/ChainForecast.lean).

The [empirical TV transition](../paper/statistics/window-transition.md) combines [FullEvent](Probability/Windows/FullEvent.lean), [PairProbability](Probability/Pairs/PairProbability.lean) and [LongSupport](Probability/Windows/LongSupport.lean). The pair distance includes one extra state for all windows outside the rounded grid. The longer-window statement uses a separating event with empirical probability one, uniformly in the length.

[PairPoisson](Probability/Pairs/PairPoisson.lean), theorem **RulerInterval.Pairs.poisson_tv**, proves the [Poisson law for counts of adjacent gap pairs](../paper/statistics/pair-occupancy.md). [PairIndex](Probability/Pairs/PairIndex.lean) checks the order of the two gaps and both endpoints. Rebuild the entire dependency chain with `python lean/rebuild.py PATH_TO_MATHLIB PairIndex`.

[WindowTransition](Probability/Windows/WindowTransition.lean) proves one exceptional fraction bound simultaneously for all positive window lengths. [PairSup](Probability/Pairs/PairSup.lean) identifies the critical distance with the supremum over all events, including windows outside the grid.

### Power-law diameter and enumeration

[Part III](Guides/superlinear.md) is proved in [PowerMarks](Diameter/Superlinear/PowerMarks.lean). It covers eventual exact diameter and full-layer enumeration for normalized point sets, with relative error at most $\exp(-a K^p)$ for some $a>0$. [SharpRejection](Diameter/Rejection/SharpRejection.lean) gives the matching lower bound, proving that the logarithm of the rejected fraction has magnitude $\Theta(K^p)$.

The [finite grid bounds](../paper/diameter/grid-program.md) use [CellSandwich](Diameter/Construction/CellSandwich.lean) for compression and expansion and [CellSpan](Diameter/Construction/CellSpan.lean) for minimum diameter.

The [power-law diameter formula](../paper/diameter/grid-constant.md) uses [CellConstant](Diameter/Grid/CellConstant.lean) for the normalized limit and [CellPrecision](Diameter/Grid/CellPrecision.lean) for the two-sided relative approximation. [CellFinite](Diameter/Grid/CellFinite.lean) removes the redundant distance constraints.

[CellStability](Diameter/Grid/CellStability.lean) proves the [explicit logarithmic modulus](../paper/diameter/grid-stability.md) for the power-law constant.

[CellZero](Diameter/SmallExponent/CellZero.lean) proves the [small-exponent limit](../paper/diameter/grid-zero.md). [CellPowerBound](Diameter/SmallExponent/CellPowerBound.lean) gives explicit global bounds.

[CellOne](Diameter/SmallExponent/CellOne.lean) and [CellStrict](Diameter/SmallExponent/CellStrict.lean) prove the [single-grid and two-grid bounds](../paper/diameter/grid-mixture.md).

[CellFirstOrder](Diameter/SmallExponent/CellFirstOrder.lean) proves the [first correction at zero](../paper/diameter/grid-first-order.md) via [CellLogBounds](Diameter/SmallExponent/CellLogBounds.lean).

[CellLinearError](Diameter/SmallExponent/CellLinearError.lean) proves the [linear remainder](../paper/diameter/grid-linear-error.md) for the endpoint expansion. [CellRulers](Diameter/SmallExponent/CellRulers.lean) transfers the leading term to optimal point sets with the order of limits explicit.

[ShiftLower](Diameter/SmallExponent/ShiftLower.lean) retains the distance dependence in the second moment. [ShiftSecond](Diameter/SmallExponent/ShiftSecond.lean) proves the explicit [remainder bound](../paper/diameter/grid-second-order.md) and its eventual form for every threshold below one half.

## Part II entry points

| Claim | Declaration |
| --- | --- |
| Number of normalized optimal point sets modulo reflection | [Marks.optimal_ruler_count](Counting/Optimal/PointCount.lean) |
| Both moving-window limits with any choice of orientations | [Marks.uniform_ruler_windows](Probability/Windows/OrientationRule.lean), [Marks.distant_past_windows](Probability/Windows/PastLimit.lean) |
| Growing-window empirical test, fixed tolerance | [Marks.exponential_windows](Probability/Windows/Exponential.lean) |
| Continuous law of any fixed positive length, all grid sizes | [Marks.chain_law](Probability/Markov/SeedStep.lean) |
| Exponential concentration around the continuous forecast | [Marks.continuous_test](Probability/Markov/SeedStep.lean), [RulerInterval.optimal_orthant](Probability/Windows/NonnegativeTest.lean) |
| Invariance under a single continuous transition | [Marks.stationary](Probability/Markov/StationaryChain.lean) |
| Nonempty sample, bijection and exceptional fractions | [Marks.window_probability and Marks.continuous_probability](Probability/Windows/RulerProbability.lean) |

For the complete dependency chain of these declarations, run `python lean/rebuild.py /path/to/mathlib4 RulerProbability StationaryChain PastLimit NonnegativeTest`. [Revision 1d78d15](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/1d78d1545db8e28836f47140d60cad06ec764fc1/lean) pins an earlier version of the proof sources.


## Counting and probability

| Modules | Checked result | Related results |
| --- | --- | --- |
| [Saturation](Foundations/Saturation.lean), [Adjacency](Foundations/Adjacency.lean), [ExactRuler](Foundations/ExactRuler.lean) | Exact adjacency product for inventory words and decomposition into accepted and rejected words. When the accepted set is nonempty it gives precisely the minimizing gap lists. | LM nonemptiness is proved in [Attainment](Counting/Optimal/Attainment.lean) for large sizes. [PowerMarks](Diameter/Superlinear/PowerMarks.lean) covers superlinear powers. |
| [LastExit](Probability/Euler/LastExit.lean), [TourBEST](Probability/Euler/TourBEST.lean), [LMBEST](Probability/Euler/LMBEST.lean) | Fixed-first-edge BEST, exit-list counts and the exact fraction of routings that give a readable circuit for each fixed square pairing in Part II. | The [combined proof](Guides/attainment.md) uses the averaged circuit bound. |
| [LMGraph](Probability/Euler/LMGraph.lean), [LMCounts](Probability/Euler/LMCounts.lean), [TourHits](Probability/Paths/TourHits.lean) and [supporting proofs](Guides/tour-hits.md) | The concrete arc inventory, block model and finite joint bound on single circuits with many hits, including label multiplicities and both falling-factorial losses. | See the [strict mass and probability bounds](Guides/tour-hits.md). The [combined estimate](Counting/Optimal/AboveShort.lean) covers every distance from $K+4+U$ onward at explicit scales. The [short range and combination](Guides/attainment.md) are also checked. |
| [Concentration](Probability/Concentration/Concentration.lean) | Finite conditional exponential tail estimates. | [WindowTail](Probability/Concentration/WindowTail.lean) and [InventoryTail](Probability/Concentration/InventoryTail.lean) handle both the truncated chain in Part I and exact inventories in Part III. |
| [WindowTV](Probability/Windows/WindowTV.lean), [Mixing](Probability/Markov/Mixing.lean), [RulerEntropy](Counting/Optimal/RulerEntropy.lean) | Finite KL chain rule, Pinsker inequality, mixing, and a discrete conditional window bound for every nonempty family attaining the greedy diameter under the distance constraints. | The [rounded-chain comparison](Guides/rounding.md) completes this step. |
| [Scaling](Diameter/Scaling/Scaling.lean), [WordMass](Probability/Concentration/WordMass.lean), [BinomialMode](Counting/Inventory/BinomialMode.lean), [Inventory](Counting/Inventory/Inventory.lean), [InventoryCount](Counting/Inventory/InventoryCount.lean), [InventoryBridge](Counting/Inventory/InventoryBridge.lean) | Symmetric scaling, stationary word probabilities and [a finite transfer inequality](Guides/transfer.md) allowing zero multiplicities. | [SuperlinearMain](Diameter/Superlinear/SuperlinearMain.lean) completes the application with a direct append argument for small layers. |

The [point-set proof](Guides/attainment.md) uses a minimum coordinate of zero to fix translations. The Python experiments are separate finite tests.

## [Single-circuit probability](../paper/counting/single-circuit.md)

The end-to-end finite statement [AllLayers.relative_error](Probability/Circuits/CircuitEstimate.lean) concerns the actual sample space of square pairings and vertex routings in [LMGraph](Probability/Euler/LMGraph.lean). It gives an explicit bound on the relative error for every layer, with no hypotheses about graph regularity or concentration. [AllLayers.sharp_uniform](Probability/Circuits/LayerMirror.lean) gives the lower bound $3/(4s)$.

* [TreeIndicator](Probability/Circuits/TreeIndicator.lean) and [MatrixTrees](Probability/Circuits/MatrixTrees.lean) prove the rooted determinant formula. [AveragedTree](Probability/Circuits/AveragedTree.lean), [GridAverage](Probability/Circuits/GridAverage.lean) and [SingleCircuit](Probability/Euler/SingleCircuit.lean) remove the random pairings by determinant averaging.
* [ThresholdSpectrum](Probability/Circuits/ThresholdSpectrum.lean), [TreeDerivative](Probability/Circuits/TreeDerivative.lean), [ParityProduct](Probability/Circuits/ParityProduct.lean) and [FullLayer](Probability/Circuits/FullLayer.lean) evaluate the full layer from the characteristic polynomial.
* [PartialTrees](Probability/Circuits/PartialTrees.lean), [LayerRows](Probability/Circuits/LayerRows.lean), [LayerDet](Probability/Circuits/LayerDet.lean), [LayerRatio](Probability/Circuits/LayerRatio.lean) and [AllLayers](Probability/Circuits/AllLayers.lean) give the exact recurrence including the middle case. The matrix definitions in the first two files agree by definitional equality.

[GridCircuit](Probability/Circuits/GridCircuit.lean) proves the cofactor formula for a balanced finite simple digraph with positive degrees and any rectangle partition. [PartitionLaw](Probability/Circuits/PartitionLaw.lean) proves partition independence and the explicit error bound for the threshold graph, including partitions in which the root loop shares its label with other arcs. [Peak](Probability/Circuits/Peak.lean) proves the location of the maximum and an explicit logarithmic estimate. [ArbitraryTail](Diameter/Linear/ArbitraryTail.lean) proves the uniform superpolynomial joint bound and the limit in Section 4 for the Part II block experiment.

## [Greedy.lean](Foundations/Greedy.lean)

The input is a list of positive gaps. The function `segSums` lists sums of all nonempty contiguous segments with multiplicity. These are the differences of the corresponding partial sums. Theorems `greedy_lower_bound_of_segSums` and `greedy_eq_iff_perm_of_segSums` prove the diameter lower bound and characterize equality under arbitrary distance capacities. Theorems `lm_ruler_lower_bound` and `lm_ruler_eq_iff_perm` specialize this to the explicit cubic expression and inventory in [Part II](../paper/counting/optimal.md). The exact excess identity gives the sum of the two nonnegative penalties for unused cheap gaps and gaps above the cutoff.

## [ShortMass.lean](Foundations/ShortMass.lean)

Theorem `RulerMass.short_mass` proves the finite weighted pair-plus-triple inequality in [Part III, Section 4](../paper/diameter/superlinear.md) in a denominator-cleared form. For its application take L to list the occupied letters once, a to vanish elsewhere and peak to bound a. Use a common integer scaling of the normalized rational weights h from Section 2 via the rational ratios $a_i/A=h_{T-i}-h_{T-i-1}$, with $h_0=0$. The two masses are homogeneous of degree two. D clears the remaining middle-letter denominators. The hypothesis clearDenom specifies the triple contribution r for each middle letter after that multiplication.

For d = T + u, the pair term uses x > u. In a triple the last letter is d − x − y. The restrictions x + y ≥ T and x ≤ u enforce the two adjacent-sum constraints. The program checks the algebraic inequality on lists of natural weights. The interpretation in terms of stationary paths and the normalization argument are in the manuscript.

## [TwoCandidates.lean](Foundations/TwoCandidates.lean)

Theorem `RulerLong.at_most_two` proves the deterministic packing bound used in the long-distance estimates in all three parts. If partial sums are strictly increasing and every two-gap sum is at least T, the list of earlier marks compatible with a new gap in an interval of width less than T has length at most two.

## Long distances in Part II

[AllLong](Diameter/Linear/AllLong.lean) proves the following bound for the actual gap list in [Part II](../paper/counting/optimal.md). Fix a block pairing with at most $M$ parallel arcs per ordered pair, and let $D>K+1$. With uniform local routings, the probability of a readable circuit with **any** distance $d\ge D$ occurring at least $d$ times is at most

$$
2\exp\left(-D+(e-1)2M|V|(1+\log K)\right).
$$

[LMLong](Diameter/Linear/LMLong.lean) proves the single-distance estimate. [ExpUnion](Probability/Concentration/ExpUnion.lean) selects one witness per violating sample and sums the resulting finite geometric bound. No cutoff on the diameter is needed.

* [ExitExposure](Probability/Euler/ExitExposure.lean) swaps two unused exits of the same source. [ExitMean](Probability/Euler/ExitMean.lean) derives the conditional mean on the actual prefix fibers. [ExitBudget](Probability/Euler/ExitBudget.lean) includes walks that stop early. [ExitTail](Probability/Euler/ExitTail.lean) applies the exponential supermartingale to these histories.
* [ExitLetters](Probability/Euler/ExitLetters.lean) and [DistanceEdges](Probability/Euler/DistanceEdges.lean) bound the number of eligible exits by $2M$. [SegmentEnd](Foundations/SegmentEnd.lean) counts the new contiguous sums when one letter is appended. [LongTail](Probability/Euler/LongTail.lean) identifies this count with the adapted hits and bounds the original count by including the final return.
* [ReadEvent](Probability/Paths/ReadEvent.lean) reads the source weights in orbit order. [CircuitEvent](Probability/Euler/CircuitEvent.lean) injects violating single circuits into violating exit lists. In this proof every outgoing order is random. Successful lists starting with the specified edge form a subset, and the total number of lists equals the number of all routings. The bound is on a joint event before conditioning on success. It does not require a lower bound on success for each pairing.

### Removing the multiplicity cap and conditioning

[Switching](Probability/Paths/Switching.lean) proves a factorial tail for a uniform color-preserving permutation. For a row of size $a$ and a column of size $b$ in a class of size at least $ab$, let $H_k$ count permutations with at least $k$ row-to-column hits. For $k\ge1$, swap a hit with a position outside both the row and the column preimage. There are at least $(k+1)(a-1)(b-1)$ choices above level $k$, and at most $(a-1)(b-1)$ reverse choices at or above level $k$. If $H_{k+1}>0$ the common factor is positive. Thus $(k+1)H_{k+1}\le H_k$. The first step uses $H_1\le H_0$.

[CellGeometry](Diameter/Construction/CellGeometry.lean) proves the class-size condition by crossing two arcs in a rectangle. [AveragedLong](Diameter/Linear/AveragedLong.lean) adds the exceptional probability $|V|^2/(M+1)!$ to the fixed-pairing bound, averaging over all pairings before conditioning.

For $4\le K$, $0\le t\le K$, $\log K\ge30$ and integer $D\ge20K(\log K)^2$, [PolynomialLong](Diameter/Linear/PolynomialLong.lean) uses $M=\lceil2\log K\rceil$ to obtain $6/K^4$ for the joint event. [ConditionalLong](Diameter/Linear/ConditionalLong.lean) uses the single-circuit lower bound to obtain $12/K^2$ for the conditional probability. This holds for every choice of the block parameters in the Part II graph. It concerns the distribution of experiments conditioned on a readable circuit. It does not assert uniformity over distinct gap lists.
