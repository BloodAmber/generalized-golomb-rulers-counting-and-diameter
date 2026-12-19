# Counting rulers with distance-dependent multiplicities

Research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed.

**Exact finite counting.** A [finite recurrence](exact-transfer.md) gives both the interval count and the number of minimum-diameter LM rulers with a fixed number of marks, up to translation and reflection. The latter includes a fixed-word correction that vanishes under a checkable inventory condition. No worst-case speedup is claimed. [Interval theorem](lean/ShortTotal.lean) · [Orbit theorem](lean/ShortOrbit.lean) · [Small checks](check_transfer.py)

**Power-law diameter constant.** For every $0<p\le1$ and $f(d)\sim cd^p$, a [finite linear programming formula](grid-constant.md) brackets the limit of $D_f(n)/(n(n/c)^{1/(p+1)})$ to arbitrary relative precision. The size of the program may be very large. [Lean limit](lean/CellConstant.lean) · [Relative error](lean/CellPrecision.lean)

**Linear remainder.** The [weighted shift bound](grid-second-order.md) gives $\liminf_{p\downarrow0}(C(p)-1-p\log p)/p\ge 1/2$. [Lean proof](lean/ShiftSecond.lean)

**First correction at zero.** We prove $C(p)=1-p\log(1/p)+O(p)$ as $p\downarrow0$. [Explicit remainder](grid-linear-error.md) · [Lean proof](lean/CellLinearError.lean) · [First-order limit](grid-first-order.md) · [Point-set theorem](lean/CellRulers.lean). The same constant satisfies $C(p)<1$ for $0<p<1$ and tends to one as $p$ decreases to zero. [Two-grid construction](grid-mixture.md) · [Endpoint proof](grid-zero.md) · [Quantitative stability](grid-stability.md)

[Finite diameter bounds from a linear program](grid-program.md) apply to power envelopes with $0<p\le1$. A common random grid shift yields the lower bound. Four matchings per distance suffice for the reverse construction. [Lean proofs](lean/CellSandwich.lean)

We study **linear-multiplicity rulers** and both counting questions in Gupta and O'Bryant, [arXiv:2605.14229, Section 7, Problem 5](https://arxiv.org/abs/2605.14229v2). [OEIS A400045](https://oeis.org/A400045) counts the rulers in a fixed interval, including the empty set and singletons. [Theorem 1 in Lean](lean/interval.md) gives a two-term asymptotic for the logarithm of this sequence. [Theorem 3](optimal.md) treats the second question, counting minimum-diameter rulers up to translation and reflection.

**Empirical window transition.** For a single random interval ruler with $f(d)=cd+O(d^{1-\alpha})$ and $c,\alpha>0$, the [full empirical TV distance](window-transition.md) to the rounded chain tends to zero for one gap, to $e^{-c}c^{\lfloor c\rfloor}/\lfloor c\rfloor!$ for two gaps, and to one for every length at least three. For linear-multiplicity rulers these limits are $0,1/e,1$. [Simultaneous Lean bound over all lengths](lean/WindowTransition.lean) · [Exact TV identity for pairs](lean/PairSup.lean) · [Uniform separation at all longer lengths](lean/LongSupport.lean).

**Poisson statistics of adjacent gap counts.** A [separate theorem](pair-occupancy.md) treats the interval model with $f(d)=cd+O(d^{1-\alpha})$. Count each ordered pair of consecutive gap values $1\le i,j\le K+1$, $i+j\ge K$, including those that occur zero times. The histogram of these counts on a random ruler converges in total variation to $\mathrm{Poisson}(c)$, with exponentially small exceptional fractions at every fixed tolerance. Here $K=\lfloor(3n/c)^{1/3}\rfloor$. [Lean theorem](lean/PairPoisson.lean) · [Indexing of actual gaps](lean/PairIndex.lean).

For generalized Golomb rulers with superlinear power-law bounds on distance multiplicities, [Theorem 5](superlinear.md) gives an exact minimum diameter for all sufficiently large sizes. Theorem 6 counts the minimizers at full layers with relative error $\exp(-\Omega(K^p))$. The [Lean proof](lean/PowerMarks.lean) covers both statements for point sets. The [versioned Part III](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/a0ee9bd3aae0171cafefb6520221f512df6d483f/superlinear.md) strengthens the error bound in the archived PDF. The [matching lower bound](sharpness.md) is also [proved in Lean](lean/SharpRejection.lean). The fraction of adjacency words rejected by the remaining constraints is $\exp(-\Theta(K^p))$.

[Cite this draft](CITATION.bib) · [Main Lean declarations](lean/MainResults.lean) · [Theorem types and axiom lists](lean/main-results.txt) · [Earlier window results at 79fa4af](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/79fa4afecc796d49d01af4786996556668419d9d) · [Archived manuscript](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/b520e9a938b5a4c92155d193d1f45a8300ee9457/rulers.pdf)

[Exact minimum diameter and growing windows, Theorems 3–4](optimal.md) · [Superlinear capacities, Theorems 5–6](superlinear.md) · [Lean scope](lean/README.md) · [Earlier PDF](rulers.pdf) · [Finite checks](verify.py) · [Scaling checks](check_scaling.py) · [中文摘要](summary-zh.md)

A [separate note on sublinear multiplicities](sublinear.md) gives an asymptotic diameter argument for $1-10^{-9}\le p<1$. It is outside the PDF. [Lean proves the diameter asymptotic](lean/SublinearAsymptotic.lean) for normalized point sets, including the endpoint $p=1$. The Lean development includes [joint path counts](lean/tour-hits.md) and [an inventory transfer inequality](lean/transfer.md). [Lean now proves the asymptotic count in Theorem 3](lean/PointCount.lean) for normalized point sets modulo reflection, with error at most $120m^{37/40}$. The [proof guide](lean/attainment.md) details the counting argument. The [Lean proof of the moving-window estimate](lean/rounding.md) compares the stationary chains by integrating over whole paths.

The [single-circuit probability note](single-circuit.md) gives an exact recurrence for the randomized threshold graph in Part II. It identifies the maximizing layer and proves a uniform relative error bound of order $\log K/K$. The [Lean proof](lean/PartitionLaw.lean) gives the same probability and error bound for every partition of the arcs into directed rectangles. The note and its [exact checks](check_tree.py) are separate from the PDF.

The [Lean proof for large minimum-diameter LM rulers](lean/attainment.md) covers every distance range and gives a finite lower bound on the number of distinct oriented minimizers. Its explicit size threshold is very conservative. [Williams](https://doi.org/10.5281/zenodo.24362078) treats the diameter question for all sizes.

[Exponential concentration on a single optimal ruler](empirical.md) gives a tail bound for spatial averages of bounded tests of growing windows. For fixed tolerance the exceptional fraction is at most $2\exp(-c m/r)$. The [Lean proof](lean/Exponential.lean) covers arbitrary deterministic orientations and position-dependent tests against the exact rounded forecast.

## Overview

An LM ruler is a set of integers in which distance $d$ occurs at most $d-1$ times. How many rulers are there, and how much freedom remains if the diameter must be as small as possible? We obtain the same entropy per gap, up to a vanishing additive error, for both ensembles at the corresponding size scale. The limiting process is explicit. Given a normalized gap $x$, the next gap is uniform between $1-x$ and $1$. Part II proves a discrete total variation approximation on growing windows even at the minimum diameter.

The main difficulty is that fixing every gap count leaves no spare capacity at small distances. A single prescribed transition graph loses a factor exponential in the number of gaps. We recover this factor by randomizing the interior of the transition matrix in squares with fixed margins. An exact cancellation makes the resulting rooted words equiprobable. Counting disjoint paths before conditioning on a single Euler tour controls the intermediate distances without assuming independence of overlapping runs.

Part III goes beyond the linear case. If $f(d)\sim cd^p$ with $p>1$, then for every sufficiently large size the cheapest gap inventory is exactly attainable. When its last layer is full we obtain a relative enumeration with exponentially small error. The mechanism changes at linear growth. Above it, an explicit scaling of the adjacency matrix gives a strict margin for short sums, and the probability cost of prescribing every letter count is small enough to preserve that margin.

## Statement

Write $R_A(d)=|\{a\in A:a+d\in A\}|$. Let $C_f(n)$ count all subsets $A$ of $\{0,\ldots,n-1\}$ with $R_A(d)\le f(d)$ for every positive integer $d$. Assume that $f$ is nonnegative, integer valued and, for fixed $c,\alpha>0$,

$$
 f(d)=cd+O(d^{1-\alpha}).
$$

We may decrease $\alpha$ to at most one. All logs are natural. Put $K=\lfloor(3n/c)^{1/3}\rfloor$ and $N=cK^2/2$.

**Theorem 1.** [Lean statement](lean/LinearCount.lean) · [Upper bound](lean/interval.md) · [Lower bound](lean/linear-lower.md)

As $n\to\infty$,

$$
 \log C_f(n)=N(\log K-1/2)+o(N).
$$

In particular for $f(d)=d-1$ this gives
$\log C_f(n)=\tfrac12(3n)^{2/3}(\tfrac13\log(3n)-\tfrac12)+o(n^{2/3})$.
For [Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2), Theorem 1 gives two terms for the logarithm of the interval count. Theorem 3 gives two terms for the logarithm of the count at minimum diameter with the number of marks fixed. Both estimates have Lean proofs. Neither estimate gives relative error $o(1)$ in the count. For related work on minimum diameters see [van Doorn and Gupta](https://arxiv.org/abs/2612.08564).

**Theorem 2.** [Lean probability limits](lean/IntervalProbability.lean) · [Window proof](lean/windows.md) · [Gap count](lean/GapLimit.lean)

Choose a set uniformly from those counted. With probability tending to one the number of gaps between successive marks is $(1+o(1))N$. For each fixed positive $r$, the empirical distribution of consecutive $r$-tuples of gaps divided by $K$ converges weakly in probability to the stationary Markov law. We state this in terms of convergence in probability against each fixed bounded continuous test. The initial distribution and transition law are

$$
 \pi(dx)=2x\,dx,\qquad P(x,dy)=\mathbf1_{1-x<y<1}\,dy/x,\quad 0<x\le1.
$$

In particular two successive normalized gaps are asymptotically uniform on the upper triangle of the unit square. For each fixed [bounded continuous test function on the nonnegative orthant](lean/NonnegativeTest.lean) $[0,\infty)^r$ and fixed positive tolerance the exceptional probability is at most $3\exp(-aK^2)$ for some $a>0$ and all sufficiently large $n$. Too few gaps to form a window counts as exceptional.

A [growing-window extension](lean/windows.md#growing-windows-of-integer-gaps) allows $r=o(\sqrt{\log K})$ and arbitrary tests of the integer gaps bounded by one. Each test may vary with $n$ and must be fixed before sampling the set. The empirical average concentrates about its expectation under the rounded continuous chain. [Lean proof](lean/GrowingInterval.lean). The [two sampling results](lean/windows.md#two-sampling-results) distinguish the law of one randomly located window from the empirical frequencies on one ruler. The former converges in total variation. For the latter we prove simultaneous event bounds after grouping windows into at most $25cK^2/\log K$ classes chosen before sampling. At length one the [full empirical TV distance](lean/windows.md#full-empirical-tv-at-length-one) tends to zero with exponentially small exceptional fractions for each fixed tolerance. The behavior changes at length three. For **every** admissible ruler, the full empirical triple distribution has TV distance tending uniformly to one from the rounded law. See the [proof and quantifiers](lean/windows.md#separation-at-length-three) and [Lean theorem](lean/TripleSupport.lean).

## 1. Upper bound for Theorem 1

We use a weight for every contiguous gap sum. For fixed $0<\delta\le1$ and $K$ large enough that $\delta\log K\ge40$, put

$$
H(x)=\min(K,x+\delta K),\qquad \beta=K^{-1}\log K.
$$

Charge $w(x)=\log H(x)+\delta-\beta x$ for $1\le x\le K$ and zero otherwise. [The row estimate and counting argument](lean/interval.md#upper-bound-by-charging-contiguous-sums) give

$$
C_f(n)\le1+n(n+1)K\exp\left(\beta n+\sum_{i\le K}f(i)w(i)\right).
$$

For an envelope $f(i)\le ci+E$ on $[1,K]$, [Ready.cost_bound](lean/IntervalEstimate.lean) bounds the exponent plus $10\log K$ by the desired main term plus $2c\delta K^2+(4c+10+E)K(\log K+1)$. For $K\ge3$ and $n\le K^4$, both eventually automatic for fixed $c$, the polynomial prefactor and empty set fit in that allowance by [Ready.log_card](lean/IntervalCost.lean). [IntervalAsymptotic](lean/IntervalAsymptotic.lean) handles the finitely many exceptions in the envelope and chooses $\delta$ before taking $K$ large.

A [quantitative version](lean/IntervalRemainder.lean) uses $\delta=40/\log K$ instead. Under the two-sided hypotheses of Theorem 1, for all sufficiently large $n$,

$$
\left|\log C_f(n)-\frac{cK^2}{2}\left(\log K-\frac12\right)\right|\le\frac{81cK^2}{\log K}.
$$

## 2. Lower bound for Theorem 1

Use $L=\lceil K^{1/2}\rceil$, $\eta=K^{-\min(\alpha/4,1/8)}$, and $q=c-(3c+3)\eta$. Join $i,j\in[L,K]$ when $i+j>K$. The walk starts proportionally to the degrees $d_i=\min(i,K+1-L)$ and chooses a uniform neighbor. We sample

$$
m=1+\left\lfloor(c/2-(10c+10)\eta)K^2\right\rfloor
$$

letters. [The truncated-chain argument](lean/linear-lower.md) proves simultaneous upper bounds $N_i\le qd_i$ on the visit counts outside a small exceptional family. It uses the two-step minorization and the conditional exponential estimate at each visit. The bounds on $N_i$ enter only at the leaves of the prefix tree. They control the budgets for overlapping two- and three-letter sums and for all longer sums. After allowing for one terminal pair, the total admissible mass is at least $1/2$ for sufficiently large $K$.

[FiniteLower](lean/FiniteLower.lean) turns this mass into a lower bound using the maximum probability of a retained word and the injectivity of the partial-sums map. [LowerScale](lean/LowerScale.lean) checks the ceiling, strict diameter inequality and capacity margins. The resulting loss is at most $(20c+20)\eta K^2(\log K+1)=o(K^2)$. Combining the bounds gives [Theorem 1](lean/LinearCount.lean).

## 3. Number of gaps in Theorem 2

For $m$ gaps the [deterministic estimate](lean/GapCeiling.lean) is $Km\le n+\sum_{i\le K}(K-i)f(i)$. This gives $m\le N+o(K^2)$. The total weight of all subsets under the weight $K^{-|A|}$ is $(1+1/K)^n$. Every set with at most $m$ gaps weighs at least $K^{-(m+1)}$. [IntervalShort](lean/IntervalShort.lean) compares this bound with Theorem 1. For each fixed $\varepsilon>0$, [GapLimit](lean/GapLimit.lean) bounds the fraction with $|m-N|>\varepsilon N$ by $\exp(-\varepsilon cK^2\log K/4)$ eventually.

## 4. Empirical windows in Theorem 2

The [window proof](lean/windows.md) compares the charged rows from Section 1 with the discrete reference chain and bounds the exponential moment of a test minus its conditional forecast. For a normalized window test $B$ and a fixed prediction horizon $p$, use $V=\sum_{j=0}^{p-1}P^jB$ on histories. The identity $V-PV=B-P^pB$ reduces a deviation of the empirical average to a sum of one-step errors with boundary loss at most $2p$. Mixing and the rounded-chain comparison control $P^pB$ uniformly. Apply the estimate to both signs and discard the small family with $m<cK^2/4$.

[WindowIdentity](lean/WindowIdentity.lean) checks the order and normalization of the sliding sum. [IntervalProbability](lean/IntervalProbability.lean) proves the two limits of exceptional fractions. All statements concern the actual uniform law on distinct subsets.

The [earlier argument with resets](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/README.md#1-near-saturation-and-the-upper-bound) is preserved for comparison. The proof above and the linked derivations follow the current Lean modules.
