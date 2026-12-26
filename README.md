# Counting rulers with distance-dependent multiplicities

[中文版](README.zh-CN.md) · [Research PDF](pdf/rulers.pdf) · [Main theorems](#main-theorems) · [Lean verification](lean/README.md) · [BibTeX](CITATION.bib)

AI-generated research draft, 20 December 2026. Not peer reviewed.

For a finite set of integer marks, let $R_A(d)$ count pairs at distance $d>0$.
A linear-multiplicity (LM) ruler satisfies $R_A(d)\le d-1$. We study the two
counts in [Gupta and O'Bryant, §7, Problem 5](https://arxiv.org/abs/2605.14229v2)
and the effect of replacing $d-1$ by a general capacity $f(d)$.

## Two counting questions

The [Problem 5 Lean entry point](lean/Problem5.lean) displays the exact formulas, asymptotic estimates and bounds on the number of recurrence states. The [third coefficient](lean/Counting/LowerBounds/LayerThird.lean) has a separate Lean entry point.

We treat both readings of the second question. At diameter $L(4)=8$, for example, two reflection classes have four marks and six classes occur across all sizes.

| Question | What is counted | Exact formula | Asymptotic result |
| --- | --- | --- | --- |
| Interval | All subsets of $[0,n)$, including the empty set and singletons ([A400045](https://oeis.org/A400045)) | [Finite sum](paper/counting/exact-transfer.md#all-interval-rulers) | [Theorem 1](paper/counting/interval-rulers.md#statement) |
| Minimum diameter | Exactly $n$ marks, up to translation and reflection | [Recurrence and symmetry correction](paper/counting/exact-transfer.md#minimum-diameter-with-a-fixed-number-of-marks) | [Theorem 3](paper/counting/optimal.md) |
| Diameter $L(n)$ | Any number of marks, up to translation and reflection | [Sum over sizes](paper/counting/relative-transfer.md#fixed-diameter-with-any-number-of-marks) | [Relative error at most $\exp(-K^2/8)$ eventually](lean/Counting/Relative/SpanOrbits.lean) |

[Exact counting by sparse inclusion-exclusion](paper/counting/exact-transfer.md#exact-counting-by-sparse-inclusion-exclusion) gives memoized bit-complexity bounds of $\exp(O(n^{4/9}\log n))$ for intervals, $\exp(O(\sqrt n\log^2 n))$ for fixed-size minimizers and $\exp(O(n^{2/3}\log n))$ across all sizes at $L(n)$. Short-distance constraints deterministically bound how many other distances can violate their capacities. [Lean counting formulas](lean/Problem5.lean) · [State bounds](lean/Counting/Relative/JointAggregate.lean)

[Arbitrary thresholds and joint violations](paper/counting/exact-transfer.md#arbitrary-thresholds-and-joint-violations) gives a weighted generating function with two tests for impossible intersections.

John Akwei's [OEIS A400045](https://oeis.org/A400045) entry already gives a recursive enumeration for the interval question using all previously selected marks. Our recurrence for $m$ gaps retains offsets and distance counts only through $m$. The counts agree for $0\le n\le14$.

The [exact recurrence](paper/counting/exact-transfer.md) counts finite instances. Its worst-case speedup over enumeration is unknown. Theorems 1 and 3 give two terms in the **logarithm** of each count. The [truncated recurrences](paper/counting/relative-transfer.md) give relative errors tending to zero. A simple closed asymptotic formula remains open here.

For every positive size, the [bounded search](lean/Counting/Exact/FirstSpan.lean) finds the actual minimum diameter and the [all-size formula](lean/Counting/Relative/FirstSpanOrbits.lean) counts all reflection classes there. Neither requires greedy attainment.

The [arbitrary-span estimate](paper/counting/relative-transfer.md#arbitrary-integer-spans) also applies when the prescribed integer span $S$ is outside the sequence of minimum diameters. With $K=\lfloor(3S)^{1/3}\rfloor-2$ and $B=K^2/\log K$, the relative error is at most $e^{-B}$ for sufficiently large $S$. The [mirror correction](lean/Counting/Relative/MirrorCount.lean) has logarithm $\frac{K^2}{4}(\log K-1/2)+o(K^2)$. A [two-ended recurrence](lean/Counting/Relative/MirrorEquivalent.lean) approximates the symmetric subfamily itself with relative error tending to zero.

For uniform interval rulers, the [short-distance saturation bound](paper/counting/interval-rulers.md#5-saturation-of-short-distances) controls all pair counts together. With $K=\lfloor(3n)^{1/3}\rfloor$ and $B=K^2/\log K$, fewer than $33B$ of the $K(K-1)/2$ available pairs at distances through $K$ are missing except on a fraction at most $e^{-5B}$ for sufficiently large $n$.

The [gap histogram theorem](paper/counting/interval-rulers.md#6-a-quantitative-law-for-the-entire-gap-histogram) gives a total variation bound of $159/\log K$ against the discrete law proportional to $i-1$ on $1\le i\le K$. The same exceptional probability bound $e^{-5B}$ covers deviations of the gap count from $K^2/2$ larger than $513K^2/\log^2 K$.

The [generating polynomial by number of marks](paper/counting/relative-transfer.md#the-generating-polynomial-by-number-of-marks) has a zero-free sector around the positive axis for radii at least $K^{-1/32}$. In this sector up to radius $K^{1/32}$, a single truncated recurrence has relative error at most $e^{-80B}$ for sufficiently large $n$. The angular half-width is $\pi/(3\lceil2400B/\log K\rceil)$.

### Smaller tables for relative enumeration

Put $B=K^2/\log K$ and $R=K^{37/20}$. In the interval problem $K=\lfloor(3n)^{1/3}\rfloor$. At diameter $L(n)$ we take $K$ with $n-1=K(K+1)/2+t$ and $0\le t\le K$. The bounds hold for sufficiently large $K$.

| Count | Table size bound | Relative error bound | Lean |
| --- | --- | --- | --- |
| Interval | $\exp(O(n^{2/3}/\log n))$ | $e^{-B}$ | [IntervalTotal](lean/Counting/Relative/IntervalTotal.lean) |
| Exactly $n$ marks at $L(n)$ | $\exp(O(\sqrt n\log n))$ | $e^{-10R}$ | [JointTotal](lean/Counting/Relative/JointTotal.lean) |
| All sizes at $L(n)$ | $\exp(O(n/\log n))$ | $e^{-B}$ | [SpanTotal](lean/Counting/Relative/SpanTotal.lean) |

For fixed-size minimizers the [joint sieve](paper/counting/relative-transfer.md#a-sieve-for-joint-distance-violations) checks nearby distances and uses inclusion-exclusion through order $K-1$ for the remaining distances. A [joint tail estimate](lean/Counting/Relative/JointTail.lean) controls the error even when many distances are hit in one step. The [state bound](lean/Counting/Relative/JointState.lean) applies to memoized evaluation. The Lean recursion itself does not cache results.

For intervals the [adaptive stopping rule](paper/counting/relative-transfer.md#adaptive-truncation-for-the-interval-count) reduces the table bound to $\exp(o(n^{2/3}/\log n))$ with relative error at most $\exp(-B/\log K)$. It tests the computed truncated count against an explicit upper bound on the excess. [Lean proof](lean/Counting/Relative/FineTables.lean)

[One adaptive table for many spans](paper/counting/relative-transfer.md#one-adaptive-horizon-for-many-spans) gives relative error at most $e^{-B/(2\log K)}$ for both oriented and reflection-class counts over the last $\lfloor K^3/(6\log^6 K)\rfloor$ spans below $n$. For either count $X(S)$, taking $n=S+1$ gives $\log X(S)=(K^2/2)(\log K-1/2)+(\pi^2/6+o(1))B$. [Lean proof](lean/Counting/Relative/FineSpanThird.lean)

[Prescribing both span and number of marks](paper/counting/relative-transfer.md#prescribing-both-span-and-number-of-marks) gives a uniform local count, a relative transfer estimate and a large deviation principle conditional on span. For $k$ marks put $W=B/\log K$, $d=(K^2/2-k)/W$ and $I(d)=(\sqrt d-\sqrt{\pi^2/6})^2$. On any compact range of deficits, restrict to $S\ge L(k)$. The [uniform estimate](lean/Counting/Relative/EdgeCompact.lean) reaches the endpoint $d=0$ and uses $I(\max(d,0))$ for the local count. The [lower bound](lean/Counting/Relative/EdgeLower.lean) holds at every span above or equal to the minimum for sufficiently large $k$. The horizon $H\ge6(v+\varepsilon)W$ suffices for relative error $e^{-vB}$ for any fixed $v,\varepsilon>0$ in the same span range. One horizon covers the whole compact set, including exponentially rare sizes. [Lean proof](lean/Counting/Relative/FineTiltRatio.lean)

For relative error $e^{-W}$, the [adaptive rule for prescribed sizes](paper/counting/relative-transfer.md#a-common-adaptive-horizon-for-prescribed-sizes) uses the truncated counts to choose a common horizon $J=o(W)$. All recurrence tables through $J$ together have $\exp(o(B))$ entries. [Lean theorem](lean/Counting/Relative/FineSharedRatio.lean)

These estimates use the [two-choice bound](paper/counting/relative-transfer.md#a-subexponential-recurrence-for-a-fixed-number-of-marks) for fixed-size minimizers and [local counting with weighted transitions](paper/counting/relative-transfer.md#a-shorter-recurrence-without-a-prescribed-inventory) for the other two counts. Lean verifies the frontier and counter state bounds. The polynomial factors for span and gap count are detailed in the paper.

**Prior work on diameter.** [Williams](https://doi.org/10.5281/zenodo.24362078) gives the exact LM diameter for every size (Problem 7). [Ivers](https://doi.org/10.5281/zenodo.25140821) also reports a Lean formalization for every size. [Van Doorn and Gupta, Theorem 1](https://arxiv.org/abs/2612.08564) give the leading diameter asymptotic for $p\ge1$. We use our own large-size attainment argument in the enumeration proofs. Part III studies eventual exact equality and enumeration for $p>1$.

## Main theorems

| Part | Paper and scope | Lean entry points |
| --- | --- | --- |
| I · Interval rulers | [Theorems 1–2](paper/counting/interval-rulers.md) on counting, gap counts and window laws | [Count](lean/Counting/Interval/LinearCount.lean) · [Probability](lean/Probability/Windows/IntervalProbability.lean) |
| II · Minimum diameter | [Theorems 3–4](paper/counting/optimal.md) on the number and local structure of minimizers | [Count](lean/Counting/Optimal/PointCount.lean) · [Windows](lean/Probability/Windows/OrientationRule.lean) |
| III · Superlinear capacities | [Theorems 5–6](paper/diameter/superlinear.md) on eventual exact diameter and relative enumeration at full layers for $p>1$ | [Point sets](lean/Diameter/Superlinear/PowerMarks.lean) · [Rejection rate](lean/Diameter/Rejection/SharpRejection.lean) |

### Further results

- **Prescribed number of marks.** Put $z=\pi^2/6$ and $W=K^2/(\log K)^2$. A uniform LM interval ruler typically has $K^2/2-(z+o(1))W$ marks. For any integer sequence of mark counts $j$ with $(K^2/2-j)/W\to d>0$, the log probability of exactly $j$ marks, divided by $K^2/\log K$, tends to $-(\sqrt d-\sqrt z)^2$. [Proof](paper/counting/interval-rulers.md#12-counting-at-a-prescribed-number-of-marks) · [Lean point probabilities](lean/Counting/Interval/MarkTiltCount.lean) · [Concentration](lean/Counting/Interval/MarkTiltTypical.lean). These conclusions [extend to the capacities of Theorem 1b](paper/counting/interval-rulers.md#transfer-to-nonmonotone-capacities).
- **Third term of the LM interval count.** For $K=\lfloor(3n)^{1/3}\rfloor$, the difference $\log C(n)-K^2(\log K-1/2)/2$ divided by $K^2/\log K$ tends to $\pi^2/6$. [Proof](paper/counting/interval-rulers.md#10-the-exact-third-coefficient) · [Lean theorem](lean/Counting/LowerBounds/LayerThird.lean)
- **Critical perturbations.** When $(f(d)-d)(\log d)^2/d\to\lambda$ for any real $\lambda$, the third coefficient is $(\pi^2+\lambda)/6$. [Theorems 1c and 1d](paper/counting/interval-rulers.md#13-the-critical-scale-for-stability) · [Lean limit](lean/Counting/LowerBounds/CriticalLimit.lean)
- **Large deviations.** The shift $\lambda/6$ in the normalized mark deficit gives the same rate function for all these capacities. [Theorem 2d](paper/counting/interval-rulers.md#14-a-local-count-and-a-large-deviation-principle) · [Local count](lean/Counting/LowerBounds/CriticalFixed.lean) · [Large deviation principle](lean/Counting/LowerBounds/CriticalLDP.lean)
- **Counting from the maximum size.** Throughout the critical family, let $M$ be the largest number of marks possible in the interval. Then $\log C_f(n)=M(\log(2M)-1)/2+(\pi^2/6+o(1))4M/\log(2M)$. [Theorem 1e](paper/counting/interval-rulers.md#15-counting-in-terms-of-the-maximum-number-of-marks) · [Lean proof](lean/Counting/LowerBounds/CriticalUniversal.lean)
- **Weighted counts.** Giving each mark weight $K^{c_n-1}$ with $c_n\to c>0$ leaves a mean shortfall of $(\pi^2/(6c^2)+o(1))W$ from the maximum. For fixed positive weights the log ratio to the unweighted count is determined up to $o(W)$. A change of log weight $h_n$ with $h_nW$ convergent gives a [relative estimate for the ratio](lean/Counting/LowerBounds/CriticalRatio.lean). [Theorem 1f](paper/counting/interval-rulers.md#16-weighted-enumeration-by-number-of-marks) · [Lean proof](lean/Counting/LowerBounds/CriticalResponse.lean)
- **Stability under changes of capacity.** The same third coefficient holds for $f(d)=d+o(d/(\log d)^2)$, even for nonmonotone capacities. A [finite comparison by deleting marks](paper/counting/interval-rulers.md#11-stability-under-changes-of-capacity) bounds the change in the logarithm of the count. [Lean theorem](lean/Counting/LowerBounds/DeletionThird.lean)
- **Symmetric thresholds.** The [midpoint rule](paper/counting/interval-rulers.md#symmetric-thresholds-and-the-midpoint-rule) maximizes a finite auxiliary entropy objective. [Lean theorem](lean/Counting/LowerBounds/LayerOptimal.lean)
- **Mixtures of thresholds.** A [finite entropy lower bound](paper/counting/interval-rulers.md#9-a-finite-counting-bound-for-mixtures-of-thresholds) allows a distribution of thresholds and a smaller gap cutoff. [Lean theorem](lean/Counting/LowerBounds/LayerFinite.lean)
- **Exact counts.** [State and recurrence](paper/counting/exact-transfer.md) · [Interval proof](lean/Counting/Exact/ShortTotal.lean) · [Reflection classes](lean/Counting/Exact/ShortOrbit.lean) · [Small checks](tools/check_transfer.py)
- **Local statistics.** [Empirical total variation](paper/statistics/window-transition.md) has limits $0,1/e,1$ for one, two and at least three gaps in the LM interval model. See [Poisson pair counts](paper/statistics/pair-occupancy.md) and [concentration on an optimal ruler](paper/statistics/empirical.md).
- **Diameter for power laws.** For $f(d)\sim cd^p$, $0<p\le1$, a [finite linear program](paper/diameter/grid-program.md) approximates the [normalized diameter constant](paper/diameter/grid-constant.md) to arbitrary relative precision. See [stability](paper/diameter/grid-stability.md) and [the explicit formula near one](paper/diameter/sublinear.md).
- **Small exponents.** Follow the [limit at zero](paper/diameter/grid-zero.md), [strict upper bound](paper/diameter/grid-mixture.md), [first correction](paper/diameter/grid-first-order.md), [linear error](paper/diameter/grid-linear-error.md) and [lower bound for the remainder](paper/diameter/grid-second-order.md). The linear coefficient is still undetermined.
- **Counting methods.** [Single-circuit probability](paper/counting/single-circuit.md) · [Joint path counts](lean/Guides/tour-hits.md) · [Inventory transfer](lean/Guides/transfer.md) · [Sharp superlinear rejection rate](paper/diameter/sharpness.md)

## Repository guide

[Paper sources](paper) · [Lean proofs](lean) · [PDF editions](pdf) · [Build and check scripts](tools)

## Verification and citation

[Lean guide](lean/README.md#reproduce-the-checks) · [Main declarations](lean/MainResults.lean)

Run `python -B tools/check_transfer.py` with Python 3.10+ for small exhaustive comparisons.
The [first unsaturated capacity](paper/counting/optimal.md#loss-from-the-first-unsaturated-capacity) has [matching exponential bounds](paper/counting/optimal.md#matching-exponential-bounds-for-the-first-test). The passing fraction for this test alone is $\exp(-K+O(\log K))$ when $t=K$. [Minimum-ruler bound](lean/Counting/Complements/StableRejection.lean)

The [threshold count has a Poisson binomial law](paper/counting/optimal.md#real-stability-and-a-poisson-binomial-law) for every feasible positive gap inventory under the adjacent-sum constraint. [Lean factorization](lean/Counting/Complements/StableBernoulli.lean)

For the first test alone, a [uniform relative approximation](paper/counting/optimal.md#uniform-relative-error-for-the-first-test) evaluates the group product and its derivative at one point and uses a finite Poisson sum. Its relative error is $O(\log K/\sqrt K)$ for all $0\le t\le K$. [Lean limit](lean/Counting/Complements/SteinLimit.lean) · [Numerical evaluation](tools/check_stages.py) via `first_log_approx(K, t)` returns the natural logarithm of the approximation. The group product and tilted mean use exact rationals, and the final logarithm uses floating point.

The [bidirectional factorization](paper/counting/optimal.md#7-exact-factorization-at-the-first-unsaturated-distance) gives the exact distribution of the first unsaturated distance under the adjacency restriction. The [run formula](lean/Counting/Complements/RunFormula.lean) replaces the local recursion by a finite sum of polynomial coefficients. For distinct complementary letters the [joint law](lean/Counting/Complements/RunRank.lean) reduces to two products of univariate polynomials. [Integer checks](tools/check_stages.py) include both orientations and the center.

The [finite dependence theorem](paper/counting/optimal.md#8-finite-dependence-for-a-band-of-distances) decomposes the joint counts at distances $T$ through $T+h$ for $2h<T$ into an $h$-dependent sequence of row vectors. The dependence range is sharp for general inventories. [Local statistics after the first test](paper/counting/optimal.md#local-statistics-after-the-first-test) proves stochastic domination for any subtotal of first-test hits, gives a coefficient formula for separated blocks and bounds overlapping windows. The [short-window theorem](paper/counting/optimal.md#a-short-window-for-the-entire-joint-transform) retains all crossing cells in the tilted joint Laplace transform. Under a local expected cost bound it gives vanishing relative error using expectations over logarithmically many consecutive groups. [Hard cutoffs for slot matchings](paper/counting/optimal.md#hard-cutoffs-for-slot-matchings) bounds the second passing probability after the first test. A reversible permutation of whole runs proves the required resampling law. The [overlap estimate](paper/counting/optimal.md#overlap-after-the-first-test) controls double hits and the central term. The [two-test theorem](paper/counting/optimal.md#relative-enumeration-after-two-tests) gives a conditional second passing probability of $1/2+O((1+\log K)/\sqrt K)$ uniformly for $0\le t\le K$. Multiply the adjacency count by half the first-test approximation to obtain a [relative equivalent](lean/Counting/Complements/MatchTwo.lean) for the count passing both tests. Later distances can still fail. The function `two_log_count(K, t)` in [check_stages.py](tools/check_stages.py) evaluates its logarithm. A [rank bound for overlapping triples](paper/counting/optimal.md#9-rank-bounds-for-transition-tables) controls dependence across two groups of middle letters at fixed pair counts.

After the first test, the [joint Poisson approximation](paper/counting/optimal.md#keeping-the-first-test-history) retains all first-test stage triples. Its total variation error is uniformly $O((1+\log K)/\sqrt K)$. The [same rate holds with the exact third count retained](paper/counting/optimal.md#decoupling-the-second-and-third-distances). The [three-test theorem](paper/counting/optimal.md#relative-enumeration-after-three-tests) gives a joint Poisson approximation for the next two counts under first-test conditioning. The number of words passing all three tests is asymptotic to $V_{K,t}A_{K,t}/4$ uniformly for $0\le t\le K$. See [the Lean limit](lean/Counting/Complements/MatchThree.lean) and `three_log_count(K, t)` in [check_stages.py](tools/check_stages.py). This does not impose every remaining distance constraint.

The [joint band transfer](paper/counting/optimal.md#10-joint-enumeration-without-fixing-adjacent-pairs) removes the pair-count condition. For a fixed gap multiset it computes the joint histogram at distances $T$ through $T+h$ with $2h<T$. Its [Lean proof](lean/Counting/Complements/FrontPGF.lean) keeps a table of free slots between stages. [Run the integer checks](tools/check_frontier.py) with `python -B tools/check_frontier.py`.

[Section 11](paper/counting/optimal.md#11-a-rank-separation-between-row-statistics-and-the-early-word) shows why the observable matters. The joint table of earlier and later rows has rank at most $(m+1)^{3(h+1)} 4^{h+1}$. The exponent is linear in $h$ even in the lower bound. [Two adjacent rows](lean/Counting/Complements/RunAdjacent.lean) can give rank at least $(n+1)^h$ for $m=8hn+1$. For the entire early word the [least uniform degree](lean/Counting/Complements/FrontExponent.lean) lies between $\binom{h}{2}$ and $\binom{h+2}{2}$. Both bounds use the actual distribution on admissible words. The [row degree](lean/Counting/Complements/PieceExponent.lean) lies between $h$ and $3(h+1)$ and is [strictly smaller](lean/Counting/Complements/PieceSeparation.lean) than the early-word degree for $h\ge8$. These ranks do not bound the running time of arbitrary algorithms.

[Section 12](paper/counting/optimal.md#12-a-signed-transfer-with-linear-dependence-on-bandwidth-in-the-exponent) computes the full narrow-band histogram in $(m+2)^{O(h+1)}$ arithmetic operations. The [signed transfer](tools/check_signed.py) removes extra cycles by cancellation. For inventories with a late letter, Lean connects the [uncompressed matrix recursion](lean/Counting/Complements/SignedPolynomial.lean) to the exact word count for every bin test. Lean also verifies [aggregation at a given late cut](lean/Counting/Complements/SignedRecursive.lean). The full compressed algorithm and runtime bound have a written proof. A separate [gap window](lean/Counting/Complements/SignedWindow.lean) covers the all-early branch and arbitrary horizons. Its [fixed-size specialization](lean/Counting/Complements/SignedOptimal.lean) has the same relative limit and still requires joint counters.

Other checks cover [Euler tours](tools/check_tours.py), [tree counts](tools/check_tree.py), [complement counts](tools/check_complements.py) and [scaled weights](tools/check_scaling.py).

The [formal verification guide](lean/README.md) distinguishes individual Lean statements from the surrounding mathematical exposition.

Use the [versioned BibTeX entries](CITATION.bib) for the result you cite.

The [English collection](pdf/rulers.pdf) includes all 19 papers and notes. The [Chinese guide](pdf/guide-zh.pdf) covers the main results and worked examples. See [build instructions](tools/README.md) for both editions.
