# Part I. Counting rulers in an interval

[Research overview](../../README.md) · [Part II](optimal.md) · [Part III](../diameter/superlinear.md)

AI-generated research draft, 20 December 2026. Not peer reviewed.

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

**Theorem 1.** [Lean statement](../../lean/Counting/Interval/LinearCount.lean) · [Upper bound](../../lean/Guides/interval.md) · [Lower bound](../../lean/Guides/linear-lower.md)

As $n\to\infty$,

$$
 \log C_f(n)=N(\log K-1/2)+o(N).
$$

In particular for $f(d)=d-1$ this gives
$\log C_f(n)=\tfrac12(3n)^{2/3}(\tfrac13\log(3n)-\tfrac12)+o(n^{2/3})$.
For [Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2), Theorem 1 gives two terms for the logarithm of the interval count. Theorem 3 gives two terms for the logarithm of the count at minimum diameter with the number of marks fixed. Both estimates have Lean proofs. The separate [truncation theorem](relative-transfer.md) uses these lower bounds to obtain relative error $o(1)$ for both counts. For related work on minimum diameters see [van Doorn and Gupta](https://arxiv.org/abs/2612.08564).

**Theorem 2.** [Lean probability limits](../../lean/Probability/Windows/IntervalProbability.lean) · [Window proof](../../lean/Guides/windows.md) · [Gap count](../../lean/Counting/Interval/GapLimit.lean)

Choose a set uniformly from those counted. With probability tending to one the number of gaps between successive marks is $(1+o(1))N$. For each fixed positive $r$, the empirical distribution of consecutive $r$-tuples of gaps divided by $K$ converges weakly in probability to the stationary Markov law. We state this in terms of convergence in probability against each fixed bounded continuous test. The initial distribution and transition law are

$$
 \pi(dx)=2x\,dx,\qquad P(x,dy)=\mathbf1_{1-x<y<1}\,dy/x,\quad 0<x\le1.
$$

In particular two successive normalized gaps are asymptotically uniform on the upper triangle of the unit square. For each fixed [bounded continuous test function on the nonnegative orthant](../../lean/Probability/Windows/NonnegativeTest.lean) $[0,\infty)^r$ and fixed positive tolerance the exceptional probability is at most $3\exp(-aK^2)$ for some $a>0$ and all sufficiently large $n$. Too few gaps to form a window counts as exceptional.

A [growing-window extension](../../lean/Guides/windows.md#growing-windows-of-integer-gaps) allows $r=o(\sqrt{\log K})$ and arbitrary tests of the integer gaps bounded by one. Each test may vary with $n$ and must be fixed before sampling the set. The empirical average concentrates about its expectation under the rounded continuous chain. [Lean proof](../../lean/Probability/Windows/GrowingInterval.lean). The [two sampling results](../../lean/Guides/windows.md#two-sampling-results) distinguish the law of one randomly located window from the empirical frequencies on one ruler. The former converges in total variation. For the latter we prove simultaneous event bounds after grouping windows into at most $25cK^2/\log K$ classes chosen before sampling. At length one the [full empirical TV distance](../../lean/Guides/windows.md#full-empirical-tv-at-length-one) tends to zero with exponentially small exceptional fractions for each fixed tolerance. The behavior changes at length three. For **every** admissible ruler, the full empirical triple distribution has TV distance tending uniformly to one from the rounded law. See the [proof and quantifiers](../../lean/Guides/windows.md#separation-at-length-three) and [Lean theorem](../../lean/Probability/Windows/TripleSupport.lean).

## 1. Upper bound for Theorem 1

We use a weight for every contiguous gap sum. For fixed $0<\delta\le1$ and $K$ large enough that $\delta\log K\ge40$, put

$$
H(x)=\min(K,x+\delta K),\qquad \beta=K^{-1}\log K.
$$

Charge $w(x)=\log H(x)+\delta-\beta x$ for $1\le x\le K$ and zero otherwise. [The row estimate and counting argument](../../lean/Guides/interval.md#upper-bound-by-charging-contiguous-sums) give

$$
C_f(n)\le1+n(n+1)K\exp\left(\beta n+\sum_{i\le K}f(i)w(i)\right).
$$

For an envelope $f(i)\le ci+E$ on $[1,K]$, [Ready.cost_bound](../../lean/Counting/Interval/IntervalEstimate.lean) bounds the exponent plus $10\log K$ by the desired main term plus $2c\delta K^2+(4c+10+E)K(\log K+1)$. For $K\ge3$ and $n\le K^4$, both eventually automatic for fixed $c$, the polynomial prefactor and empty set fit in that allowance by [Ready.log_card](../../lean/Counting/Interval/IntervalCost.lean). [IntervalAsymptotic](../../lean/Counting/Interval/IntervalAsymptotic.lean) handles the finitely many exceptions in the envelope and chooses $\delta$ before taking $K$ large.

A [quantitative version](../../lean/Counting/Interval/IntervalRemainder.lean) uses $\delta=40/\log K$ instead. Under the two-sided hypotheses of Theorem 1, for all sufficiently large $n$,

$$
\left|\log C_f(n)-\frac{cK^2}{2}\left(\log K-\frac12\right)\right|\le\frac{81cK^2}{\log K}.
$$

## 2. Lower bound for Theorem 1

Use $L=\lceil K^{1/2}\rceil$, $\eta=K^{-\min(\alpha/4,1/8)}$, and $q=c-(3c+3)\eta$. Join $i,j\in[L,K]$ when $i+j>K$. The walk starts proportionally to the degrees $d_i=\min(i,K+1-L)$ and chooses a uniform neighbor. We sample

$$
m=1+\left\lfloor(c/2-(10c+10)\eta)K^2\right\rfloor
$$

letters. [The truncated-chain argument](../../lean/Guides/linear-lower.md) proves simultaneous upper bounds $N_i\le qd_i$ on the visit counts outside a small exceptional family. It uses the two-step minorization and the conditional exponential estimate at each visit. The bounds on $N_i$ enter only at the leaves of the prefix tree. They control the budgets for overlapping two- and three-letter sums and for all longer sums. After allowing for one terminal pair, the total admissible mass is at least $1/2$ for sufficiently large $K$.

[FiniteLower](../../lean/Counting/LowerBounds/FiniteLower.lean) turns this mass into a lower bound using the maximum probability of a retained word and the injectivity of the partial-sums map. [LowerScale](../../lean/Counting/LowerBounds/LowerScale.lean) checks the ceiling, strict diameter inequality and capacity margins. The resulting loss is at most $(20c+20)\eta K^2(\log K+1)=o(K^2)$. Combining the bounds gives [Theorem 1](../../lean/Counting/Interval/LinearCount.lean).

## 3. Number of gaps in Theorem 2

For $m$ gaps the [deterministic estimate](../../lean/Counting/LowerBounds/GapCeiling.lean) is $Km\le n+\sum_{i\le K}(K-i)f(i)$. This gives $m\le N+o(K^2)$. The total weight of all subsets under the weight $K^{-|A|}$ is $(1+1/K)^n$. Every set with at most $m$ gaps weighs at least $K^{-(m+1)}$. [IntervalShort](../../lean/Counting/Interval/IntervalShort.lean) compares this bound with Theorem 1. For each fixed $\varepsilon>0$, [GapLimit](../../lean/Counting/Interval/GapLimit.lean) bounds the fraction with $|m-N|>\varepsilon N$ by $\exp(-\varepsilon cK^2\log K/4)$ eventually.

## 4. Empirical windows in Theorem 2

The [window proof](../../lean/Guides/windows.md) compares the charged rows from Section 1 with the discrete reference chain and bounds the exponential moment of a test minus its conditional forecast. For a normalized window test $B$ and a fixed prediction horizon $p$, use $V=\sum_{j=0}^{p-1}P^jB$ on histories. The identity $V-PV=B-P^pB$ reduces a deviation of the empirical average to a sum of one-step errors with boundary loss at most $2p$. Mixing and the rounded-chain comparison control $P^pB$ uniformly. Apply the estimate to both signs and discard the small family with $m<cK^2/4$.

[WindowIdentity](../../lean/Probability/Windows/WindowIdentity.lean) checks the order and normalization of the sliding sum. [IntervalProbability](../../lean/Probability/Windows/IntervalProbability.lean) proves the two limits of exceptional fractions. All statements concern the actual uniform law on distinct subsets.

The [earlier argument with resets](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/README.md#1-near-saturation-and-the-upper-bound) is preserved for comparison. The proof above and the linked derivations follow the current Lean modules.

## 5. Saturation of short distances

Specialize to $f(d)=d-1$ for $d\ge1$, and draw $A$ uniformly from the interval rulers counted by $C_f(n)$. Write $K=\lfloor(3n)^{1/3}\rfloor$, $B=K^2/\log K$ and

$$
 a_d=d-1-R_A(d),\qquad M=\sum_{d=1}^K a_d,\qquad
 W=\frac{\log K}{2K}\sum_{d=1}^K (K-d)a_d.
$$

All pairs contribute to $R_A(d)$, including those separated by intervening marks. The total capacity in this range is $K(K-1)/2$.

**Proposition.** [Lean proofs of both bounds](../../lean/Counting/Relative/Saturation.lean).
For all sufficiently large $n$, simultaneously for all real $t,u$,

$$
 \Pr(W\ge t)\le \exp(123B-t),\qquad
 \Pr(M\ge 33B+u)\le \exp(-5B-8u).
$$

In particular, except for a fraction at most $e^{-5B}$, the total unused capacity is less than $33B$. Individual distances can still have unused capacity.

**Proof.** Use the certificate in §1 with $\delta=40/\log K$ and $\beta=\log K/K$. Group the exceptional sets $W\ge t$ by the vector of pair counts at $0\le d<K$. There are at most $K^K$ vectors. For each represented vector set the capacities below $K$ equal to its counts and keep the original capacities elsewhere. Every member of the group satisfies these reduced constraints. The price inequality $w(d)\ge\beta(K-d)/2$ on $1\le d\le K$ saves at least $W$ in the certificate cost. The omitted coordinate $K$ has zero weight in $W$.

The [original cost](../../lean/Counting/Relative/ScaleTail.lean) is at most $F+120B$ with $F=K^2(\log K-1/2)/2$. Write $C'$ for the reduced cost. Since $C'\ge0$, the [certificate bound](../../lean/Counting/Interval/IntervalUpper.lean) gives at most $(1+n(n+1)K)e^{C'}$ sets in a group, including the possible empty set. For large $K$, $n\le K^4$ and $1+n(n+1)K\le K^{11}$, so the vector count times this prefactor is at most $e^{2B}$. Dividing by $C_f(n)\ge e^{F-B}$ from the [lower estimate](../../lean/Counting/Relative/IntervalTotal.lean) proves the first assertion. The grouping requires no independence between counts.

For $j=\lceil16K/\log K\rceil$, each $a_d$ with $d\le K-j$ has coefficient at least $8$ in $W$. The remaining at most $j$ coordinates each have $a_d\le K$. Consequently $8M\le W+8jK\le W+136B$ for large $K$. Apply the first bound with $t=128B+8u$.

## 6. A quantitative law for the entire gap histogram

Continue with uniform LM rulers in $[0,n)$. Let $m=\max(|A|-1,0)$ and let $g_i$ count consecutive gaps of length $i$. Write $\mu_A(i)=g_i/m$ when $m>0$ and take the zero measure otherwise. Set $Q=K(K-1)/2$ and let $\nu_K$ assign mass $(i-1)/Q$ at $1\le i\le K$, with zero mass elsewhere.

**Theorem.** [Lean statement and proof](../../lean/Counting/Relative/GapLaw.lean).
For sufficiently large $n$, outside a single exceptional family of probability at most $\exp(-5B)$,

$$
 |m-K^2/2|\le 513K^2/\log^2 K,\qquad
 \sup_D |\mu_A(D)-\nu_K(D)|\le 159/\log K.
$$

Here $B=K^2/\log K$. The supremum is over finite sets of positive integers, which suffices for total variation since both supports are finite. In particular $D$ can depend on the realized ruler. The estimate compares two discrete laws on the original integer lattice.

### A separate charge for each gap

Put $T=n+\sum_{i=1}^K(i-1)(K-i)=n+K(K-1)(K-2)/6$. We first prove the [length estimate](../../lean/Counting/Relative/LengthTail.lean), valid for every real $b$ once $n$ is sufficiently large,

$$
 \Pr(m\le b)\le \exp\left(123B-\frac{\log K}{4K}(T-Kb)\right).
$$

Use $H,w,\beta,\delta$ from §5 and §1. Replace the span price $\beta$ by $3\beta/4$, charge $\beta K/4$ per gap, and replace $w(i)$ by $v(i)=w(i)-\beta(K-i)/4$ on $[1,K]$ and zero elsewhere. The lower bound on $w$ gives $v\ge w/2\ge0$.

For an existing first gap $y$ (use $K$ at the root), the [row sum](../../lean/Counting/Relative/LengthTilt.lean) over $1\le x\le n$ of

$$
 H(x)\exp\big(-3\beta x/4-\beta K/4-v(x)-v(x+y)\big)
$$

is at most $H(y)$. Indeed for $x\le K$ the term equals $\exp(-\delta-v(x+y))$. For $x+y\le K$ sum the backward geometric bound with rate $\beta/4$ to get at most $8/\beta$. The remaining $x\le K$ contribute at most $\min(y,K)e^{-\delta}$. For $x>K$, sum $K\exp(-\beta K/4-3\beta x/4)$ to get at most $2Ke^{-\beta K}/\beta$. These three bounds fit the [row allowance](../../lean/Counting/Interval/IntervalRows.lean) in Ready.absorb.

The [prefix tree](../../lean/Counting/Relative/LengthTree.lean) charges $v$ on every contiguous sum. Prepending $x$ adds at least the two displayed charges. For $b\ge0$, summing over lengths at most $b$ and accounting for [placements and the empty set](../../lean/Counting/Relative/LengthCount.lean) gives the prefactor $1+n(n+1)K$ times the exponential of

$$
 \frac{3\beta n}{4}+\sum_{i=1}^K(i-1)v(i)+\frac{\beta Kb}{4}
 =\beta n+\sum_{i=1}^K(i-1)w(i)-\frac{\beta}{4}(T-Kb).
$$

The cost, prefactor and denominator bounds of §5 give the length estimate. For $b<0$ the event is empty.

### From length to total variation

Take $b=T/K-512B/\log K$. The length estimate excludes $m\le b$ with probability at most $e^{-5B}$. Since $T/K\ge K^2/2-K$, $K\le B/\log K$ eventually, and §3 gives $m\le K^2/2+3K$, the length assertion follows. In particular $m\ge K^2/3$ eventually.

The [gap counts](../../lean/Counting/Relative/GapSlack.lean) satisfy $g_i\le i-1$ and

$$
 \sum_{i=1}^K (i-1-g_i)(K-i)\le T-Km.
$$

Indeed each gap $x$ contributes at least $K$ to $x+\max(K-x,0)$ and their sum of lengths is at most $n$. Thus the weighted deficit for gaps with coefficient $\beta/2$ is at most $256B$. Applying the same strip estimate as in §5 gives $8\sum_{i=1}^K(i-1-g_i)\le256B+136B$, hence at most $49B$ missing gaps.

For [any event](../../lean/Counting/Relative/GapEvents.lean) $D$, we have $Q\nu_K(D)\le m\mu_A(D)+49B$. Since $m\le Q+4B$, this implies $m(\nu_K(D)-\mu_A(D))\le53B$. Apply the same bound to $[1,K]\setminus D$ for the reverse inequality, using that the two empirical masses sum to at most one. Divide by $m\ge K^2/3$.

## Related notes

The [single-circuit probability note](single-circuit.md) gives an exact recurrence for the randomized threshold graph in Part II. It identifies the maximizing layer and proves a uniform relative error bound of order $\log K/K$. The [Lean proof](../../lean/Probability/Circuits/PartitionLaw.lean) gives the same probability and error bound for every partition of the arcs into directed rectangles. See the [exact checks](../../tools/check_tree.py).

The [Lean proof for large minimum-diameter LM rulers](../../lean/Guides/attainment.md) covers every distance range and gives a finite lower bound on the number of distinct oriented minimizers. Its explicit size threshold is very conservative. [Williams](https://doi.org/10.5281/zenodo.24362078) treats the diameter question for all sizes.

[Exponential concentration on a single optimal ruler](../statistics/empirical.md) gives a tail bound for spatial averages of bounded tests of growing windows. For fixed tolerance the exceptional fraction is at most $2\exp(-c m/r)$. The [Lean proof](../../lean/Probability/Windows/Exponential.lean) covers arbitrary deterministic orientations and position-dependent tests against the exact rounded forecast.
