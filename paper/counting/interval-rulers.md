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
For [Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2), Theorem 1 gives two terms for the logarithm of the interval count. [Theorem 1a](#10-the-exact-third-coefficient) adds the term $\pi^2 K^2/(6\log K)$ with error $o(K^2/\log K)$. [Theorem 1b](#11-stability-under-changes-of-capacity) extends this third term to $f(d)=d+o(d/(\log d)^2)$. Theorem 3 gives two terms for the logarithm of the count at minimum diameter with the number of marks fixed. Both estimates have Lean proofs. The separate [truncation theorem](relative-transfer.md) uses these lower bounds to obtain relative error $o(1)$ for both counts. For related work on minimum diameters see [van Doorn and Gupta](https://arxiv.org/abs/2612.08564).

[Section 12](#12-counting-at-a-prescribed-number-of-marks) determines the logarithmic count at a prescribed number of marks and the second term of the typical cardinality. Both results extend to the capacities of Theorem 1b. [Section 13](#13-the-critical-scale-for-stability) determines the exact change of the coefficient under critical perturbations of either sign. [Section 14](#14-a-local-count-and-a-large-deviation-principle) gives the local count and a large deviation principle for the shifted deficit. [Section 15](#15-counting-in-terms-of-the-maximum-number-of-marks) expresses the count in terms of the maximum feasible size.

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

For the LM interval model, [Section 12](#12-counting-at-a-prescribed-number-of-marks) sharpens the first-order result below to an explicit second term and gives point probabilities on the logarithmic scale.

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

## 7. A positive third term for interval counts

For the LM capacity $f(a)=a-1$ at positive distances, put $K=\lfloor(3n)^{1/3}\rfloor$, $F=K^2(\log K-1/2)/2$ and $B=K^2/\log K$. For all sufficiently large $n$,

$$
 B/250\le \log C(n)-F\le 81B.
$$

The upper bound follows from Section 1. We prove the lower bound by averaging two threshold graphs. This spreads the transition probability across more edges at a cost quadratic in the separation of the thresholds. Section 10 determines the limiting coefficient using a family of mixtures. See [third_order](../../lean/Counting/LowerBounds/BlendScale.lean).

### A walk with a span budget

Take integers $r\ge100$, $k=K-r\ge10000r$ and $I=[6r,k+2r]\cap\mathbb N$. For $i,j\in I$, let $G_b(i,j)$ indicate that both letters are at most $b$ and $i+j>b$. Set

$$
 e=(G_k+G_{k+2r})/2,\quad d_i=\sum_j e_{ij},\quad P_{ij}=e_{ij}/d_i,\quad Z=\sum_i d_i.
$$

Start at any virtual letter in $I$ and use the next $m$ letters as the gaps. Write $N_i$ for their multiplicities. Set

$$
 \eta=r^2/(4K^2),\quad c=1-40\eta,\quad m=\lfloor K^2/2-95r^2\rfloor.
$$

Assume $K\le r^2$, $r\log K\le k/158$, $K^3/3\le n\le k^4$ and $1536K^4\log k\le r^5$.

The degree in layer $b$ is zero above $b$ and otherwise $\min(i,b+1-6r)$. Thus $r\le d_i\le\min(i,k)$. Removing letters below $6r$ from a full layer loses at most twice the sum of their degrees. Averaging gives $Z\ge K^2/2-72r^2$. With $M(b)=b(b+1)(2b+1)/6$, the event $N_i\le cd_i$ for every $i$ implies

$$
 \sum_i iN_i\le c(M(k)+M(k+2r))/2<K^3/3.
$$

Indeed the average is $K^3/3+Kr^2+K^2/2+r^2/2+K/6\le K^3/3+3Kr^2$, and the discount on the cubic term alone is $10Kr^2/3$. See [the sums](../../lean/Counting/LowerBounds/BlendTotals.lean) and [finite parameters](../../lean/Counting/LowerBounds/BlendParameters.lean).

### Visits and distance counts

The [two-step bound](../../lean/Counting/LowerBounds/BlendMixing.lean) is $(P^2)_{ij}\ge d_j/(4k^2)$. Indeed the upper layer gives at least $\min(i,j)$ common neighbours if neither row is truncated at the bottom, and in general at least $\min(i,j,k+2r+1-6r)$. Each contributes at least $1/(4d_i k)$. The common-neighbour count dominates $\min(d_i,d_j)$.

Put $t=\log(1+\eta)$. For each $j$ the exponential of

$$
 t(N_j-1)-\eta\sum_{s=1}^{m-1}P_{X_s j}
$$

has expectation at most one by conditioning on successive letters $X_s$ and using $1+u\le e^u$. Since $\eta r\ge1$ and $t(1+\eta)\ge\eta$, except on mass at most $k\exp(-t\eta r)$ we have simultaneously

$$
 N_j\le(1+\eta)\sum_i N_iP_{ij}+2\eta d_j.
$$

By reversibility $v_j=N_j/d_j$ satisfies $v\le Pv+\eta(V+2)$ where $V=\max_j v_j$. Iterate twice at a maximizer and apply the two-step bound to $V-v$. This gives $ZV-m\le 8k^2\eta(V+2)$. Now $Z>8k^2\eta$ and $m+(2c+4)4k^2\eta\le cZ$ by the mass bound. Hence $V\le c$. See [visit control](../../lean/Counting/LowerBounds/BlendVisitTail.lean).

For $a\le k$ only single gaps can contribute. For $k<a<2(k+1)$ every occurrence uses at most three gaps, since consecutive gaps sum to at least $k+1$. Write $S_a=d_a$ on $I$ and zero elsewhere. The weighted contributions of pairs and triples are

$$
 U_a=\sum_{i+j=a}e_{ij},\qquad W_a=\sum_{i+j+l=a}e_{ij}P_{jl}.
$$

We have $S_a+U_a+W_a\le a$. Up to $k+2r$, each of the first two terms is at most $a/2$ and triples vanish. Above $k+2r$ the single term vanishes and the two diagonals give $U_a\le 2k+2r+1-a$. Triples vanish through $k+6r$. Beyond that point their middle letter must satisfy $j\ge2k+2-a$. For fixed $j$ the contribution is at most one by summing $P_{jl}$ over $l$, so $W_a\le k+2r+1-(2k+2-a)$. These bounds give the claim. See [short capacity](../../lean/Counting/LowerBounds/BlendTriples.lean).

Let $Y(x,y,z)$ indicate $x+y=a$ or $x+y+z=a$, let $L(x,y)$ be its mean over the next letter from $y$, and $A(x)$ its mean over two transitions from $x$. Thus $\sum_x d_x A(x)=U_a+W_a$. For a prefix of length $s$ let $H$ count hits in complete three-letter windows. The exponential of

$$
 \frac12\left(tH+\log(1+\eta L(X_{s-1},X_s))-\eta\sum_{j=1}^{s-1}A(X_j)\right)
$$

has expectation at most one, omitting the logarithm for $s<2$. On appending a letter, Cauchy–Schwarz separates the completed hit from the new pending factor. Their conditional exponential moments before taking square roots are respectively the old pending factor and $1+\eta A(X_s)\le\exp(\eta A(X_s))$. This handles overlap. On the visit event the sum of means is at most $c(a-S_a)$, and the actual count is at most $cS_a+H+1$ including the last pair. Thus the mass satisfying the visit bounds but exceeding $(1+\eta)ca+1$ is at most

$$
 \exp(-((1+\eta)t-\eta)ck/2).
$$

See [the window potential](../../lean/Counting/LowerBounds/BlendWindows.lean) and [short tails](../../lean/Counting/LowerBounds/BlendShort.lean).

For $a\ge2(k+1)$ the possible suffix sums before appending a gap lie in an interval of width $k-4r$. Three such sums would span at least $k+1$. Thus at most two letters complete a hit and the conditional probability is at most $2/d_i$ after letter $i$. The first letter cannot hit. On the visit event the accumulated bounds are at most $2ck$, giving the same tail estimate by the one-step exponential argument. See [long distances](../../lean/Counting/LowerBounds/BlendLong.lean).

### Counting by stationary entropy

The preceding probability estimates hold for every virtual starting letter $i\in I$. Write $p_i(g)$ for the probability of a length $m$ gap word from $i$. Since $48\log k\le\eta^2 r/2$, both exponents in the error bounds are at least $6\log k$ in absolute value. There are at most $k$ letters and at most $n\le k^4$ distances to check. Thus the total error is at most $\varepsilon=2/k^2$ by [scaled_prob](../../lean/Counting/LowerBounds/LowerProbability.lean). For $a\ge6r$ we have $(1+\eta)ca+1\le a-1$, and smaller distances never occur. For each fixed $i$, the good words therefore have mass at least $1-\varepsilon$. Taking partial sums from zero gives an injection of those words into the admissible sets.

Put $J(p)=-p\log p$ with $J(0)=0$, and let $H_i(m)=\sum_g J(p_i(g))$. For any group of at most $N\ge1$ words with total mass $u$, its entropy contribution is at most $u\log N+1-u$. Indeed $J(p)\le p\log N+1/N-p$ follows from $\log t\le t-1$ at $t=1/(Np)$ for $p>0$, and the inequality also holds at zero. Apply this separately with $N=C(n)$ for good words and $N=k^m$ for the rest. The [loss estimate](../../lean/Counting/LowerBounds/ShannonLoss.lean) is

$$
 H_i(m)\le\log C(n)+1+\varepsilon m\log k.
$$

The identity $J(pq)=qJ(p)+pJ(q)$ gives the recursion $H_i(m+1)=\sum_j J(P_{ij})+\sum_j P_{ij}H_j(m)$. Since $\sum_i d_i P_{ij}=d_j$, summing with weights $d_i$ and iterating from $H_i(0)=0$ gives

$$
 \sum_i d_i H_i(m)=mQ,\qquad
 Q=\sum_i\left(d_i\log d_i+\sum_j J(e_{ij})\right).
$$

Here $d_i P_{ij}=e_{ij}$ gives the formula for $Q$. We average the entropy bounds over starting letters, so the same word may occur for several starts without affecting the injection. See [the chain rule](../../lean/Counting/LowerBounds/ShannonWalk.lean), [the finite counting inequality](../../lean/Counting/LowerBounds/ShannonCount.lean) and [its application to rulers](../../lean/Counting/LowerBounds/BlendShannon.lean).

Put $b_i=\min(i,k-6r)$. For $i\le k$, $d_i\ge b_i$. For $i>k$, all nonzero edges have weight $1/2$ and $2d_i\ge b_i$, so the row contributes $d_i\log(2d_i)\ge d_i\log b_i$. In the interior $6r\le i\le k-6r$ there are two disjoint intervals of half-weight edges,

$$
 k<j\le k+2r,\qquad k-i<j\le k+2r-i.
$$

Each contains $2r$ letters. Together they add $2r\log 2$ to the row bound. Also

$$
 \sum_i d_i\log(K/b_i)\le\sum_i i\log(K/b_i)
 \le A,\qquad A=K(K+1)/4+114r^2.
$$

Indeed the sum of $i\log(K/i)$ through $K$ is at most $K(K+1)/4$, and the last $8r$ letters each cost at most $14r$ using $\log u\le u-1$. Combining the [two intervals](../../lean/Counting/LowerBounds/BlendBands.lean) with this [penalty](../../lean/Counting/LowerBounds/BlendPenalty.lean) gives the [entropy gain](../../lean/Counting/LowerBounds/BlendFlow.lean)

$$
 Q\ge Z\log K-A+2r(k-12r)\log 2\ge Z\log K-A+1.37rk.
$$

Since $m\le Z$, $m\le k^2$ and $A\ge1.37rk$, we obtain

$$
 \log C(n)\ge mQ/Z-1-\varepsilon m\log k
 \ge m\log K-A+1.37rk-1-2k.
$$

Use $m\ge K^2/2-100r^2$, $r\log K\le k/158$ and $K/4+114r^2+1+2k\le rk/20$. The [finite lower estimate](../../lean/Counting/LowerBounds/BlendRate.lean) becomes $\log C(n)\ge F+2rk/3$.

Finally take $r=\lfloor K/(160\log K)\rfloor$. Eventually $\log K\ge125$ and $1536\cdot161^5(\log K)^6\le K$. These imply $r\ge K/(161\log K)$, $r^5\ge1536K^4\log K$ and $20000r\le K$. Thus $K\le r^2$, $100K\le101k$ and $r\log K\le k/158$. The remaining size conditions follow from $K^3/3\le n\le(K+1)^3/3$. Hence $2rk/3\ge B/250$.

## 8. A smooth price for all distances

The LM upper bound in Section 7 can be sharpened. For every $a>0$ and every interval length $n$, [Soft.upper](../../lean/Counting/Interval/SoftUpper.lean) gives

$$
 \log C(n)\le 4an+\sum_{x=1}^{2n}x\log(1+xe^{-4ax})+a^{-2}+3\log(n+1).
$$

The main feature is a difference of shifted sequences that controls the entire row in one sum. Set $\beta=4a$ and

$$
 H(x)=x+e^{-ax}/a,\quad u_x=H(x)e^{-\beta x},\quad q_x=u_x/(1+u_x).
$$

Use height $H(x)$ on $[1,n]$ and $n+1$ elsewhere. Charge $w(x)=\log(1+u_x)$ on $[1,2n]$ and zero elsewhere. All heights are at least one. Since $aH(x)\ge1$ and $H(x+y)\le H(x)+y$, we have $H(x+y)\le H(x)e^{ay}$. Consequently $u_{x+y}\le u_x e^{-3ay}$. For $1\le x,y\le n$ the row term in Section 1 becomes

$$
 H(x)e^{-\beta x-w(x)-w(x+y)}=\frac{q_x}{1+u_{x+y}}
 \le \frac{q_x-q_{x+y}}{1-e^{-3ay}}.
$$

Summing the numerator over $x$ from $1$ to $n$ leaves $\sum_{x=1}^y(q_x-q_{x+n})\le y$. Also $y\le H(y)(1-e^{-3ay})$ since $ay\le e^{2ay}-e^{-ay}$. For $y$ outside $[1,n]$ every term is at most $q_x\le1$. This proves the [row condition](../../lean/Counting/Interval/SoftRows.lean) including the initial state.

The counting argument of Section 1 with cutoff $2n$ contributes a factor at most $(n+1)^3$ including the empty set. Replacing $H(x)$ by $x$ inside the logarithm costs at most $e^{-ax}/a$ per distance after multiplication by $x$, by $\log(1+t)\le t$. Summing costs at most $1/a^2$. This proves the finite bound.

### Retaining the logarithm near the threshold

Write $\Phi(t)=\log(1+e^{-t})$ and $D=\pi^2/12$. For $b>0$ and every nonnegative integer $m$, we use the [finite sum estimate](../../lean/Counting/Interval/SoftBasel.lean)

$$
 \sum_{i=1}^m\Phi(bi)\le D/b.
$$

To prove it, subtract the logarithmic series at $z$ and $z^2$ to get $\log(1+z)=\sum_{j\ge1}(z^j-z^{2j})/j$ for $0<z<1$. The outer sum over $i$ is finite. For fixed $j$ put $q=e^{-bj}$. The [paired geometric sum](../../lean/Counting/Interval/SoftSeries.lean) satisfies

$$
 (1-q^2)\sum_{i=1}^m(q^i-q^{2i})=q-q^{m+1}(1+q-q^{m+1})\le q.
$$

Dividing by $1-q^2$ bounds the sum by $1/(2\sinh(bj))\le1/(2bj)$. With the series factor $1/j$, the Basel identity gives the estimate.

Take $L=\log K\ge6$, $\beta=L/K$ and $a=\beta/4$. Write $p(x)=x\log(1+xe^{-\beta x})$. Our [two comparisons](../../lean/Counting/Interval/SoftSides.lean) are

$$
 \begin{aligned}
 p(x)&\le x\log x-\beta x^2+K\Phi(\beta(K-x)) &&(1\le x\le K),\\
 p(x)&\le K\Phi((\beta-3/K)(x-K)) &&(x>K).
 \end{aligned}
$$

For the first, the remaining term is $x\log(1+c/x)$ with $c=e^{\beta x}$ fixed at the chosen $x$. Its value increases when $x$ outside $c$ is replaced by $K$. Indeed for $0<s\le t$, put $u=1+c/s$ and $v=1+c/t$. The inequalities $v\log(u/v)\le u-v$ and $v\log v\ge v-1$ imply $sv\log(u/v)\le(t-s)v\log v$.

For the second, put $s=(x-K)/K$ and $z=\exp(-(\beta-1/K)(x-K))$. We have $xe^{-\beta x}\le z\le1$ since $1+s\le e^s$. The [logarithm inequality](../../lean/Counting/Interval/SoftCurve.lean)

$$
 (1+s)\log(1+z)\le\log(1+ze^{2s})
$$

follows by setting $R=(1+ze^{2s})/(1+z)$. Apply $\log u\le u-1$ at $1/R$ and $e^{2s}/R$ with weights $1,z$. The right sides cancel, giving $(1+z)\log R\ge2sz\ge s(1+z)\log(1+z)$. Substituting $z$ proves the second comparison.

The two curve sums, including $\Phi(0)\le1$ on the left, contribute at most $K(1+D/\beta)$ and $KD/(\beta-3/K)$. Using the weighted logarithm estimate of Section 1, the square sum and $n\le(K+1)^3/3$ gives the [finite estimate](../../lean/Counting/Interval/SoftEstimate.lean)

$$
 \log C(n)-F\le20KL+KD/\beta+KD/(\beta-3/K)+1/a^2.
$$

Here the polynomial prefactor contributes at most $12L$ since $n+1\le K^4$, and the excess span charge is at most $2KL$. For $L^3\le K$, the first term is at most $20K^2/L^2$. Using $1/(L-3)\le1/L+6/L^2$ and $a^{-2}=16K^2/L^2$, [Soft.third_bounds](../../lean/Counting/Interval/SoftRemainder.lean) yields for all sufficiently large $n$

$$
 \frac{B}{250}\le\log C(n)-F\le
 \left(\frac{\pi^2}{6}+\frac{36+\pi^2/2}{L}\right)B.
$$

This bounds the upper limit of the normalized remainder. Section 10 supplies a matching lower bound.

## 9. A finite counting bound for mixtures of thresholds

Section 7 removed all gaps below three times the separation of the two thresholds. Here the lower cutoff can be much smaller than the width of the threshold interval. We also allow an arbitrary finite probability distribution of thresholds. We give a finite inequality with all losses displayed. Section 10 uses this inequality to match Section 8.

### Statement

Take integers $k>0$, $s\ge0$, $1000s\le k$, $1\le L\le s+1$. Let $w_b$ be probability weights on a finite subset of $[k,k+s]$ containing $k+s$, with $p=w_{k+s}>0$. On $I=[L,k+s]\cap\mathbb N$ use the threshold matrices of Section 7. Put

$$
 e_{ij}=\sum_b w_b G_b(i,j),\quad d_i=\sum_j e_{ij},\quad
 P_{ij}=e_{ij}/d_i,\quad Z=\sum_i d_i,\quad A=(k+s)^2/p^2.
$$

Let $Q=\sum_i(d_i\log d_i-\sum_j e_{ij}\log e_{ij})$ with zero terms interpreted by continuity. Choose $\eta>0$, $1/2\le c<1$ and nonnegative integers $m,n$ subject to

$$
 \eta pL\ge1,\quad 2\eta A<Z,\quad m+(2c+4)\eta A\le cZ,\quad c\sum_i i d_i<n,
$$

and $(1+\eta)ca+1<a$ for each integer $k<a\le n$. Define

$$
 \varepsilon=|I|\exp(-\eta pL\log(1+\eta))
 +n\exp\left(-\frac{ck}{2}((1+\eta)\log(1+\eta)-\eta)\right).
$$

Let $C_m(n)$ count the LM sets in the interval with exactly $m+1$ marks. The construction uses words of exactly $m$ positive gaps, so each resulting set has this cardinality. We use $\max(1,C_m(n))$ in the entropy inequality to allow an empty family. This number is at most $C(n)$ since the empty set is always admissible. Then [Profile.finite](../../lean/Counting/LowerBounds/LayerFinite.lean) gives

$$
 \log\max(1,C_m(n))\ge mQ/Z-1-\varepsilon m\log(k+s).
$$

The distance estimates below permit $L=1$. For the counting bound the additional condition $\eta pL\ge1$ must also hold.

### Visits and short distances

Use the walk of Section 7 with transition matrix $P$. In the top layer every row has at least $L$ neighbours, since $k+s+1-L\ge L$. Thus $pL\le d_i\le\min(i,|I|)$. Rows $i,j$ have $\min(i,j,|I|)$ common neighbours in that layer. Each contributes at least $p^2/(d_i(k+s))$ to $(P^2)_{ij}$, so $(P^2)_{ij}\ge d_j/A$. See [the mixing estimate](../../lean/Counting/LowerBounds/LayerMixing.lean).

The [visit argument](../../lean/Counting/LowerBounds/LayerVisitTail.lean) in Section 7 now gives $N_i\le cd_i$ simultaneously except on mass at most the first term in $\varepsilon$. Indeed, writing $V=\max_i N_i/d_i$, the two-step estimate gives $ZV-m\le2A\eta(V+2)$ outside the exceptional set. The hypotheses imply $V\le c$. This controls the span and all distances at most $k$, since adjacent gaps sum to at least $k+1$.

For an integer $a$ let $S_a,U_a,W_a$ denote the single, pair and triple weights of Section 7 for these new edges. The inequality

$$
 S_a+U_a+W_a\le a
$$

holds for every $a$. In fact [normalized_capacity](../../lean/Counting/LowerBounds/LayerCapacity.lean) only requires a finite alphabet of positive integers and probability weights on nonnegative integer thresholds, with zero rows normalized to zero.

To prove it, fix the middle gap $j$ in a triple $i+j+l=a$. If $i\le l$, every layer $b$ contributing to $e_{ji}$ satisfies $j\le b$ and $2b+2\le a+j$, because $b+1\le i+j\le l+j$. For each such layer, summing the factor $P_{jl}$ over $l$ costs at most one since $i$ is determined by $l$. When $l<i$ use $e_{ji}P_{jl}=e_{jl}P_{ji}$ and interchange the endpoints. This gives the [middle-gap bound](../../lean/Counting/LowerBounds/LayerEnds.lean)

$$
 W_a\le 2\sum_b w_b\#\{j\in I: j\le b,\ 2b+2\le a+j\}.
$$

In layer $b$, if $a\le b$ only the single term remains and costs at most $a$. Otherwise the pair term costs at most $\max(0,2b+1-a)$, and the displayed count is at most $\min(b,a-b-1)$. Their combined cost with the factor two is at most $a$. Averaging proves the claim.

For $k<a<2k+2$ there are no longer segments to count. The [two-transition potential](../../lean/Counting/LowerBounds/LayerWindows.lean) from Section 7 applies unchanged with the new kernel. On the visit event, the sum of the starting means of completed windows is bounded by $c(a-S_a)$ by [Profile.short_budget](../../lean/Counting/LowerBounds/LayerMean.lean). At most one terminal pair lies outside the windows. Thus the mass of paths satisfying the visit constraints and violating the bound at $a$ is at most $\exp(-ck((1+\eta)\log(1+\eta)-\eta)/2)$.

### Longer segments and the first failed distance

Fix $a\ge2k+2$. Consider appending a letter $x$ after a nonempty prefix ending in $y$. Write the prefix as $g$ followed by $y$. A possible hit requires $x+y>k$ and a suffix of the prefix with sum $a-x$. In any interval of candidate letters of width at most $k$ there are at most two candidates, since two consecutive gaps already sum to at least $k+1$. Thus there are at most four candidates in $I$, and at most two if $y+s\le k$, since then $x>s$. Each costs at most $1/d_y$ in conditional probability.

Summing over prefixes on the visit event gives at most $c(2(k+s)+4s)$, as at most $2s$ letters have $y+s>k$. This suffices for $a>2k+6s$. For $2k+2\le a\le2k+6s$ we use a saving. When $y+s\le k$, the required suffix of $g$ has sum $a-x-y$ strictly positive and at most $k+6s$. Unless $g$ has a suffix with sum in $(k,k+6s]$, that suffix must be a single gap. Hence there is [at most one candidate](../../lean/Counting/LowerBounds/LayerSuffix.lean).

For these low rows subtract $1/(k+s)$ from the charge $2/d_y$ and restore it whenever $g$ has such an exceptional suffix. The reduced charge is nonnegative. Also $d_y\ge y$ for $y+s\le k$ in the alphabet, by counting the last $y$ neighbours in each layer. Summing over $s+1\le y\le k-s$ gives [low-row mass](../../lean/Counting/LowerBounds/LayerProfile.lean) at least $k^2/4$. The [number of exceptions](../../lean/Counting/LowerBounds/LayerExceptions.lean) is bounded by the total number of segments with sum in $(k,k+6s]$, by their distinct ending positions. We allow up to $2d$ hits at each smaller distance $d$ for use in Section 13. Thus there are at most $12s(k+6s)$ exceptions. Consequently the total conditional hit probability summed along the path is at most

$$
 c\left(2k+6s-\frac{k^2}{4(k+s)}\right)+\frac{12s(k+6s)}{k+s}
 \le 2ck\le ca.
$$

Here $c\ge1/2$ and $1000s\le k$. Both ranges give a bound of $c\min(a,4k)$. The [formal bound](../../lean/Counting/LowerBounds/LayerDistances.lean) even allows the forecast after the final letter and counts all exceptional prefixes.

For each step the hit indicator $X$ with conditional mean $q$ satisfies $\mathbb E[\exp(tX-(e^t-1)q)\mid\text{prefix}]\le1$. The first letter cannot hit. Iterating on the original probability tree gives the [long-distance estimate](../../lean/Counting/LowerBounds/LayerLongTail.lean) $\exp(-tu+(e^t-1)c\min(a,4k))$ for paths meeting the stated constraints with at least $u$ hits. Use $t=\log(1+\eta)$ and $u=(1+\eta)ca$. Group bad paths by the [least failed distance](../../lean/Counting/LowerBounds/LayerFirstFailure.lean). Smaller distances then obey the required bounds on those paths. The exponential argument uses the original transitions throughout, without conditioning the walk on earlier successes. Summing over at most $n$ distances gives the second term in $\varepsilon$. Finally apply the [stationary entropy count](../../lean/Counting/LowerBounds/LayerCount.lean) as in Section 7.

### A bound using only the threshold distribution

The following form avoids computing the transition matrix. For $k<x\le k+s$ put $q_x=\sum_{b\ge x}w_b$, and set

$$
 G=\sum_{x=k+1}^{k+s}\bigl(J(q_x)+J(1-q_x)\bigr),\qquad J(u)=-u\log u,\quad J(0)=0.
$$

For each integer $K\in[k,k+s]$ the following [one-dimensional bound](../../lean/Counting/LowerBounds/LayerVariational.lean) holds. Use the conditions at the start of Section 9 with

$$
 Z=\sum_b w_b\frac{b(b+1)}2-L(L-1),\qquad
 c\sum_b w_b\frac{b(b+1)(2b+1)}6<n
$$

in place of the row-sum formula and the original span test. Then

$$
 \log\max(1,C_m(n))\ge\frac mZ\left(Z\log K-\frac{K(K+1)}4-8s^2+(k-2s)G\right)
 -1-\varepsilon m\log(k+s).
$$

For the [mass and span calculation](../../lean/Counting/LowerBounds/LayerTotals.lean), in a full layer $b$ each row $i\in[1,b]$ has $i$ neighbours. Deleting rows and columns below $L$ removes exactly twice the sum of $1,\ldots,L-1$, because two deleted letters sum to at most $2s\le b$. Multiplying each surviving row sum by its index gives at most the full square sum. Average these two estimates over $b$.

For the entropy calculation put $u_i=\min(i,k-s)$. We have $u_i e_{ij}\le d_i$, since each layer containing edge $(i,j)$ has at least $u_i$ neighbours in row $i$. Each positive transition therefore costs at least $\log u_i$ in negative log probability. The row contributes at least $d_i\log u_i$ to $Q$.

For $s+1\le i\le k-s$, every layer has exactly $i$ neighbours, so $d_i=u_i=i$. For each $x\in(k,k+s]$ the two columns $x$ and $x-i$ have weights $q_x$ and $1-q_x$ respectively. Both belong to $I$ and the two column ranges are disjoint. The [additional entropy](../../lean/Counting/LowerBounds/LayerBinary.lean) in this row is therefore at least $G$. Summing over the $k-2s$ interior rows gives

$$
 Q\ge\sum_i d_i\log u_i+(k-2s)G.
$$

Finally $\sum_i d_i\log(K/u_i)\le K(K+1)/4+8s^2$. Indeed $d_i\le i$, and up to $k-s$ we can use the logarithmic loss bound from Section 7. For the remaining $2s$ letters, $i\le2(k-s)$ and $K-(k-s)\le2s$, so $i\log(K/(k-s))\le4s$. Combining this [estimate](../../lean/Counting/LowerBounds/LayerGain.lean) with the counting bound proves the formula.

### Symmetric thresholds and the midpoint rule

Take positive integers $N,R,T$ with $2001NR\le T$, put $k=T-NR$, $s=2NR$ and take $1\le L\le s+1$. Choose $1/2\ge u_0\ge\cdots\ge u_{N-1}>u_N=0$. Put mass $1-2u_0$ at $T$ and mass $u_i-u_{i+1}$ at each of $T\pm(i+1)R$ for $0\le i<N$. The masses telescope to one and the [top mass](../../lean/Counting/LowerBounds/LayerSymmetric.lean) is $u_{N-1}$. Write $H(v)=J(v)+J(1-v)$ and $D=\sum_{i=0}^{N-1}(2i+1)u_i$.

On $(T+iR,T+(i+1)R]$ the survival probability is $u_i$. On $(T-(i+1)R,T-iR]$ it is $1-u_i$. Thus [summing over both sides](../../lean/Counting/LowerBounds/LayerShellGain.lean) gives $G=2R\sum_{i=0}^{N-1}H(u_i)$. The centered second moment is $2R^2D$ by summation by parts, and the first and third centered moments vanish by symmetry. Expanding the two polynomials gives the [exact costs](../../lean/Counting/LowerBounds/LayerMoments.lean), with $M(b)=b(b+1)(2b+1)/6$,

$$
 Z=T(T+1)/2+R^2D-L(L-1),\qquad
 \sum_b w_b M(b)=M(T)+(2T+1)R^2D.
$$

For a fixed real step $a>0$ consider the auxiliary objective

$$
 S=2a\sum_{i=0}^{N-1}H(u_i)-a^2D.
$$

Its [maximum](../../lean/Counting/LowerBounds/LayerOptimal.lean) is $2a\sum_{i=0}^{N-1}\log(1+e^{-x_i})$ where $x_i=a(i+1/2)$. Indeed, for $0\le v\le1$, apply $J(v)\le v\log A+1/A-v$ with $A=1+e^x$ and the analogous inequality for $1-v$ with $A=1+e^{-x}$. Adding yields $H(v)-xv\le\log(1+e^{-x})$. Equality holds at $v=1/(1+e^x)$. The [midpoint values](../../lean/Counting/LowerBounds/LayerMidpoint.lean) $u_i=1/(1+e^{x_i})$ for $i<N$ satisfy the ordering and attain all these equalities simultaneously.

## 10. The exact third coefficient

**Theorem 1a.** For the interval count $C(n)$ with capacity $f(d)=d-1$, let $K=\lfloor(3n)^{1/3}\rfloor$ and $\ell=\log K$. Then

$$
 \log C(n)=\frac{K^2}{2}(\ell-1/2)+
 \left(\frac{\pi^2}{6}+o(1)\right)\frac{K^2}{\ell}.
$$

The [Lean statement](../../lean/Counting/LowerBounds/LayerThird.lean) uses the cardinality of the filtered powerset of $\{0,\ldots,n-1\}$. The error is additive on the logarithmic scale. For a relative approximation to $C(n)$ itself see the [truncated recurrence](relative-transfer.md).

Section 8 proves the upper bound. We prove the matching lower bound in two steps. First fix a finite grid and let $n$ tend to infinity. This order allows constants in the probability estimates to depend on every grid weight. Then compare the resulting family of lower bounds with the Basel sum.

### Realizing a fixed grid

Use the symmetric distribution from Section 9. Fix $a>0$, $N\ge1$ and the tails $u_i$. Write $p=u_{N-1}>0$, $H_*=\sum_{i=0}^{N-1}H(u_i)$ and $D=\sum_{i=0}^{N-1}(2i+1)u_i$. Choose $b>2a^2D$. Put $X=K/\ell^2$, $Y=K/\ell$, and set

$$
 R=\lfloor aY\rfloor,\quad d=\lfloor bX\rfloor,\quad T=K-d,\quad
 L=\lfloor X\rfloor,\quad k=T-NR,\quad s=2NR.
$$

Since $X\to\infty$, $X/Y\to0$ and $Y/K\to0$, eventually $R,L\ge1$, $2001NR\le T$, $L\le s+1$, and $k\le K\le k+s\le2K$. Write $U=k+s$. The [span test](../../lean/Counting/LowerBounds/LayerSpanScale.lean) holds even before multiplying by $c$. Indeed

$$
 M(T)+dT^2\le K^3/3+K^2,\qquad
 \frac{K^2+(2T+1)R^2D}{K^2X}\to 2a^2D,\qquad
 \frac{dT^2}{K^2X}\to b.
$$

The first inequality follows from $K^3-T^3\ge3dT^2$ and $T^2/2+T/6\le K^2$. Thus $M(T)+(2T+1)R^2D<K^3/3\le n$ eventually.

Take $\eta=\ell^{-3}$ and $c=1-3\eta$. Eventually $0<\eta\le1/6$. Since $L\ge X/2$ and $K/\ell^9\ge768/p$ eventually, we obtain

$$
 \eta^2 p L\ge384\ell\ge192\log U,\qquad \eta pL\ge1.
$$

For any integer $i>k$ we have $i\ge L\ge pL$, hence $(1+\eta)ci+1<i$. Also $n\le(K+1)^3/3\le U^4$. The [probability bound](../../lean/Counting/LowerBounds/LayerSlack.lean) gives $\varepsilon\le2/U^2$ by applying the scaled tail estimate with size $U$, lower mass $pL$ and rate $ck/U\ge1/4$.

Write $A=U^2/p^2$ and put

$$
 V=R^2D-Kd-L^2-36\eta K^2/p^2-1.
$$

The inventory formula in Section 9 and $U\le2K$ give $Z-9\eta A-1\ge K^2/2+V$. We have $V/(KX)\to a^2D-b$ since $R^2/(KX)\to a^2$, $L^2/(KX)\to0$ and $\eta K/X\to0$. Thus $V=o(K^2)$ and $\eta A=o(K^2)$, so $10\eta A<Z$ eventually. These [budget estimates](../../lean/Counting/LowerBounds/LayerBudgetScale.lean) permit the choice $m=\lfloor Z-9\eta A\rfloor$. Indeed $Z\le U^2\le A$, so $m+(2c+4)\eta A\le cZ$.

Set $P=K(K+1)/4+8s^2-(k-2s)2RH_*$. Since $P/K^2\to1/4$, the term $-mP/Z$ is at least $-P$ eventually. Moreover $\varepsilon m\log U\le2U$. Applying the [rounded form of Section 9](../../lean/Counting/LowerBounds/LayerFloor.lean), using $m\ge K^2/2+V$ and $K/4+1+2U\le6K$, gives

$$
 \log C(n)-\frac{K^2}{2}(\ell-1/2)
 \ge V\ell+(k-2s)2RH_*-8s^2-6K.
$$

Divide by $KY$. The first term tends to $a^2D-b$ and the remaining terms together tend to $2aH_*$. Taking $b$ arbitrarily close to $2a^2D$ from above proves that the [lower limit](../../lean/Counting/LowerBounds/LayerLiminf.lean) is at least $S=2aH_*-a^2D$.

### Approaching the Basel sum

Take the midpoint weights in Section 9. For each $i$ use the smaller value $\log(1+e^{-a(i+1)})$ in the sum for $S$. The [positive expansion](../../lean/Counting/Interval/SoftSeries.lean) of $\log(1+z)$ has terms $(z^j-z^{2j})/j$ for $j\ge1$ and $0<z<1$. Retain only $1\le j\le m$, where $m$ now denotes a fixed series cutoff. With $z_j=e^{-aj}$, the geometric identity

$$
 (1-z^2)\sum_{i=1}^N(z^i-z^{2i})=z-z^{N+1}(1+z-z^{N+1})
$$

and $1-z_j^2\le2aj$ yield the [finite lower bound](../../lean/Counting/LowerBounds/LayerGeometric.lean)

$$
 S\ge\sum_{j=1}^m\frac{z_j-2z_j^{N+1}}{j^2}.
$$

Given $t<\pi^2/6$, first choose $m$ with $\sum_{j=1}^m j^{-2}>t$. Next choose $a>0$ sufficiently small that $\sum_{j=1}^m z_j/j^2>t$. Finally choose $N$ large enough that the displayed lower bound exceeds $t$. Each limit here involves only a [finite sum](../../lean/Counting/LowerBounds/LayerBasel.lean). Fix this grid before taking $n$ large. The lower limit is at least every such $t$, which completes the proof.

## 11. Stability under changes of capacity

**Theorem 1b.** Let $f$ be any function from the nonnegative integers to the nonnegative integers such that

$$
 \frac{(f(d)-d)(\log d)^2}{d}\longrightarrow 0.
$$

Then the expansion of Theorem 1a holds for $C_f(n)$ with the same $K$ and the same coefficient $\pi^2/6$. The [Lean theorem](../../lean/Counting/LowerBounds/DeletionThird.lean) allows arbitrary changes at finitely many distances and imposes no monotonicity. For example one may alternate between $\lfloor d+d/(\log d)^3\rfloor$ and $\lfloor d-d/(\log d)^3\rfloor$ according to parity for $d\ge3$. A perturbation asymptotic to a nonzero multiple of $d/(\log d)^2$ falls outside the hypothesis.

### Finite comparison by deleting marks

Let $f,g$ be two capacities. Suppose every set counted by $C_f(n)$ has size at most $M>0$. Fix a positive integer $L$ and reals $r>0$, $\delta\ge0$ with $g(d)\ge r$ and $f(d)\le(1+\delta)g(d)$ for $d\ge L$. For any nonnegative integer $m$ satisfying

$$
 \log(n+1)+r\delta\le \frac{rm}{2M},
$$

we have the [finite comparison](../../lean/Counting/LowerBounds/DeletionCompare.lean)

$$
 C_f(n)\le C_g(n)(n+1)^{m+\sum_{d=0}^{L-1}f(d)}.
$$

Take a set counted by $C_f(n)$. Delete all left endpoints of pairs at distances $1\le d<L$. This uses at most $\sum_{d<L} f(d)$ deletions. For the current set $A$, write $h_d=R_A(d)$ and assign weights to the remaining distances $L\le d<n$,

$$
 w_d(A)=\mathbf1_{h_d>g(d)}\exp\left(\frac r{g(d)}(h_d-g(d))\right),
 \qquad \Phi(A)=\sum_{L\le d<n}w_d(A).
$$

Initially $\Phi(A)<(n+1)e^{r\delta}$. Every deletion weakly decreases every weight. For a violated distance $d$, there are exactly $h_d$ distinct [left endpoints](../../lean/Counting/LowerBounds/DeletionPairs.lean) of its pairs. Deleting any one of them reduces $h_d$ by at least one. The weight therefore falls by at least $w_d(A)r/(2g(d))$, using $1-e^{-t}\ge t/2$ for $0\le t\le1$. The bound also holds if the violation disappears. Summing these decreases over all choices of one mark and then over distances gives

$$
 \sum_{x\in A}\left(\Phi(A)-\Phi(A\setminus\{x\})\right)\ge\frac r2\Phi(A).
$$

If $\Phi(A)>0$, some choice of mark leaves potential at most $e^{-r/(2M)}\Phi(A)$ by [averaging](../../lean/Counting/LowerBounds/DeletionStep.lean). This uses all affected distances together, including pairs sharing a mark. After [at most $m$ further deletions](../../lean/Counting/LowerBounds/DeletionLong.lean) the potential is less than one. Every violation contributes at least one, so the remaining set obeys $g$. Each deletion can be reversed by specifying one of $n$ positions, with an extra symbol to pad unused steps. This [bounds the number of preimages](../../lean/Counting/LowerBounds/DeletionEncode.lean) and proves the comparison.

### Cost on the third-term scale

Suppose $f,g$ both satisfy the hypothesis of Theorem 1b. Put $\ell=\log K$, $X=K/\ell^2$, and fix $\varepsilon>0$. Use

$$
 L=\lfloor X\rfloor,\quad r=X/4,\quad M=3K^2,\quad
 \delta=\varepsilon/\ell^2,\quad m=\lceil12\varepsilon KX\rceil.
$$

For large $K$, $L\ge X/2$ and $L^2\ge K$. Thus for $d\ge L$ we have $\log d\ge\ell/2$ and $g(d)\ge d/2\ge r$. Each of $f(d),g(d)$ differs from $d$ by at most $\varepsilon d/(16(\log d)^2)$. Hence $f(d)-g(d)\le\varepsilon d/(2\ell^2)\le\delta g(d)$. These estimates hold [uniformly above the cutoff](../../lean/Counting/LowerBounds/DeletionCut.lean).

There is a fixed $C\ge0$ with $f(d)\le2d+C$ for every $d$. Consequently $\sum_{d<L}f(d)\le3X^2$ eventually. The [gap bound](../../lean/Counting/LowerBounds/GapCeiling.lean) with slope two gives at most $K^2+(6+C)K$ gaps since $n\le(K+1)^3/3$. In particular every set has size at most $M$ for large $K$.

Now $\log(n+1)\le4\ell\le r\delta$ eventually, since $K/\ell^5\to\infty$, and $rm/(2M)\ge2r\delta$. Also $3X^2+m\le16\varepsilon KX$ eventually. The [comparison on taking logs](../../lean/Counting/LowerBounds/DeletionRate.lean) gives

$$
 \log C_f(n)-\log C_g(n)\le64\varepsilon K^2/\ell.
$$

Interchanging $f,g$ and then taking $\varepsilon$ arbitrarily small proves that the difference is $o(K^2/\ell)$. The choice $g(d)=d-1$ for $d>0$ transfers Theorem 1a to $f$.

## 12. Counting at a prescribed number of marks

For the LM interval model set

$$
 \ell=\log K,\quad F=\frac{K^2}{2}(\ell-1/2),\quad
 B=K^2/\ell,\quad W=K^2/\ell^2,\quad z=\pi^2/6.
$$

Write $C_m(n)$ for the number of sets with exactly $m+1$ marks. In this section $A$ is uniform among all $C(n)$ sets, including the empty set.

**Theorem 2a.** Let $m=m(n)$ be any sequence of nonnegative integers such that $(K^2/2-m)/W\to d$ for a fixed $d>0$. Then $C_m(n)>0$ eventually and

$$
 \log C_m(n)=F+\bigl(2\sqrt z\sqrt d-d+o(1)\bigr)B.
$$

Equivalently, with $I(d)=(\sqrt d-\sqrt z)^2$,

$$
 \frac1B\log\Pr\{|A|=m+1\}\longrightarrow -I(d).
$$

See the [Lean proofs of both limits](../../lean/Counting/Interval/MarkTiltCount.lean). These are point probabilities on a logarithmic scale. No averaging over nearby integers is required.

**Theorem 2b.** Put $D(A)=(K^2/2-|A|)/W$. For $0<d<z$ consider the event $D(A)\le d$ and for $d>z$ consider $D(A)\ge d$. For every $v<I(d)$ either event in its indicated range has probability at most $e^{-vB}$ eventually. In particular, for each $\varepsilon>0$ there exists $v>0$ such that for all sufficiently large $n$,

$$
 \Pr\{|D(A)-z|\ge\varepsilon\}\le 2e^{-vB}.
$$

Thus the typical number of marks is $K^2/2-(z+o(1))W$ in probability. The [one-sided estimates](../../lean/Counting/Interval/MarkTiltTail.lean) and [concentration theorem](../../lean/Counting/Interval/MarkTiltTypical.lean) use actual set cardinality. The difference of one between marks and gaps has no effect on either limit.

### An upper bound with a weight per gap

Fix $c>0$. Put $\beta=c\ell/K$, $a=\beta/4$ and $t=(c-1)\ell$. Replace the odds $u_x$ in Section 8 by $H(x)e^{t-\beta x}$ and use the resulting prices $w(x)$. Multiplication by $e^t$ preserves the bound on $u_{x+y}/u_x$. Thus the [row inequality](../../lean/Counting/Interval/MarkTiltRows.lean) still holds when each transition includes the factor $e^t$.

For any family $S$ of admissible sets with $t\,\mathrm{gaps}(A)\ge h$ throughout $S$, the [prefix tree estimate](../../lean/Counting/Interval/MarkTiltTree.lean) and [sum over lengths](../../lean/Counting/Interval/MarkTiltFamily.lean) give

$$
 |S|\le (n+1)^3\exp\left(\beta n+\sum_{x=1}^{2n}(x-1)w(x)-h\right).
$$

Indeed each word of length $m$ receives the additional factor $e^{tm}$ in its terminal weight. For nonempty sets the bound uses at most $n$ translations, $n+1$ possible gap counts, and initial height $n+1$. If the empty set belongs to $S$, then $h\le0$ and the displayed factor covers that extra set too.

The [height correction](../../lean/Counting/Interval/MarkTiltCost.lean) costs at most $a^{-2}$ as in Section 8. The [two sides of the sum](../../lean/Counting/Interval/MarkTiltSides.lean) now use $\beta K=\ell+t$. Below $K$ the linear part of each summand gains $tx$, while the two error sums retain the rates $\beta$ and $\beta-3/K$. With $J=\pi^2/12$, the resulting [bound](../../lean/Counting/Interval/MarkTiltEstimate.lean) for the exponent including $3\log(n+1)$ is

$$
 F+tK(K+1)/2-h+20K\ell+2\beta K^2+
 KJ/\beta+KJ/(\beta-3/K)+a^{-2}.
$$

If $(1-c)D(A)\ge u$ on $S$, we may take $h=tK(K+1)/2+uB-2(c+1)K\ell$. This allows for the difference between marks and gaps and for the linear term in $K(K+1)/2$. Hence for large $K$

$$
 |S|\le\exp(F+(E_c(K)-u)B),
$$

$$
 E_c(K)=(24+4c)\ell^2/K+J/c+J/(c-3/\ell)+16/(c^2\ell)\longrightarrow z/c.
$$

See [the finite inequality](../../lean/Counting/Interval/MarkTiltBound.lean) and [its normalization](../../lean/Counting/Interval/MarkTiltScale.lean). For the one-sided events take $c=\sqrt z/\sqrt d$ and $u=(1-c)d$. Then $z/c-u=2\sqrt z\sqrt d-d=z-I(d)$. Dividing by the count in Theorem 1a proves the one-sided assertions. Apply these bounds at $z\pm\min(\varepsilon,z/2)$ for concentration. For sets with exactly $m+1$ marks take $u=(1-c)(K^2/2-m-1)/W$. This gives the [upper bound for a single size](../../lean/Counting/Interval/MarkTiltLocal.lean).

### Matching the bound for one integer size

Use Section 9 with $m$ prescribed. Given any $t<2\sqrt z\sqrt d-d$, choose $0<e<\min(z,d)$ so small that $t+d<2\sqrt{z-e}\sqrt{d-e}$. By Section 10 some finite grid with step $a_0>0$ has $2a_0H_*-a_0^2D>z-e$. Here $D=\sum_i(2i+1)u_i>0$ is the grid moment from Section 9. Completing a square gives $H_*>\sqrt{z-e}\sqrt D$. Keep its weights and [change the step](../../lean/Counting/LowerBounds/LayerRescale.lean) to $a=\sqrt{d-e}/\sqrt D$. Now

$$
 a^2D<d,\qquad 2aH_*>t+d.
$$

Choose $2a^2D<b<a^2D+d$ and use the integer construction of Section 10. The same span and probability bounds hold. Since $V/W\to a^2D-b>-d$, eventually $m\le K^2/2+V\le Z-9\eta A_0$, where $A_0=U^2/p^2$ denotes the mixing cost. The [fixed-size form](../../lean/Counting/LowerBounds/LayerFloor.lean) of the counting inequality gives

$$
 \log\max(1,C_m(n))-F\ge
 (m-K^2/2)\ell+(k-2s)2RH_*-8s^2-6K.
$$

After division by $B$ the right-hand side tends to $-d+2aH_*>t$. This proves the [lower bound](../../lean/Counting/LowerBounds/LayerLocalLower.lean). Taking $t=-d$ already shows $\log\max(1,C_m(n))>0$ eventually since $F/B\to\infty$. Thus the [positive count](../../lean/Counting/LowerBounds/LayerLocalPositive.lean) itself satisfies the bound. Combining the two sides proves Theorem 2a, and subtracting Theorem 1a gives the probability limit.

### Transfer to nonmonotone capacities

**Theorem 2c.** For every capacity satisfying Theorem 1b, the [fixed-size count and point probability](../../lean/Counting/LowerBounds/DeletionLocal.lean) of Theorem 2a and the [two-sided concentration inequality](../../lean/Counting/LowerBounds/DeletionConcentration.lean) of Theorem 2b hold with the same $z,B,W$. Here $C_{f,m}(n)$ counts the sets of $m+1$ marks satisfying $f$, and the probability is uniform among all sets satisfying $f$ in the interval.

For two such capacities let $J(f,g;n)$ be the smallest number of deletions sufficient to turn every admissible set for $f$ into one for $g$, allowing a different choice of marks for each set. Section 11 shows that $J=J(f,g;n)$ satisfies $J\le16\varepsilon W$ eventually for every $\varepsilon>0$. Thus [the required number of deletions](../../lean/Counting/LowerBounds/DeletionDistance.lean) is $o(W)$ in either direction and $J\log(n+1)=o(B)$.

A set of $m+J+1$ marks leaves at least $m+1$ marks after the conversion. Discard any further marks required to leave exactly $m+1$. Admissibility is hereditary, and recording all removed positions gives the [fixed-size comparison](../../lean/Counting/LowerBounds/DeletionSlice.lean)

$$
 C_{f,m+J}(n)\le C_{g,m}(n)(n+1)^J.
$$

Let $g$ be the LM capacity and $J'=J(g,f;n)$. For the sequence in Theorem 2a we have $m\ge J$ eventually. Applying the comparison in both directions yields

$$
 C_{g,m+J'}(n)(n+1)^{-J'}\le C_{f,m}(n)
 \le C_{g,m-J}(n)(n+1)^J.
$$

Both shifted sequences have the same limiting deficit $d$. In particular the left side is positive eventually. Theorem 2a and the [logarithmic comparison](../../lean/Counting/LowerBounds/DeletionPoint.lean) give the stated count. Subtract Theorem 1b to obtain the probability limit.

Finally, an exceptional set with $|D(A)-z|\ge\varepsilon$ can be converted by at most $J$ deletions into an LM set with $|D-z|\ge\varepsilon/2$, since [the change in deficit](../../lean/Counting/LowerBounds/DeletionTypical.lean) is at most $J/W$. Recording the deletions and comparing the two total counts in the reverse direction multiplies the LM exceptional fraction by at most $(n+1)^{J+J'}$. If the LM bound is $2e^{-vB}$, the resulting bound is at most $2e^{-vB/2}$ eventually.

## 13. The critical scale for stability

**Theorem 1c.** Suppose $(f(x)-x)(\log x)^2/x\to\lambda$ for a real number $\lambda$. Retain $F,B,W,z,D$ from Section 12. For every $v>z+\lambda/6$, eventually

$$
 \log C_f(n)\le F+vB.
$$

In particular, if $\lambda<0$, then for every $0<v<-\lambda/6$,

$$
 C_f(n)\le C_{\mathrm{LM}}(n)\exp(-vB)
$$

for all sufficiently large $n$. Thus the little-oh assumption in Theorem 1b cannot be replaced by a big-oh assumption. For example, take the nonnegative integer part of $x(1+\lambda/(\log x)^2)$ for $x\ge2$ and assign any capacities for $x=0,1$. The expression is positive eventually and rounding contributes at most $(\log x)^2/x$ to the scaled error. See the [rounded example and comparison](../../lean/Counting/Interval/CriticalSharp.lean). Theorem 1d below identifies the coefficient for both signs of $\lambda$.

We prove the following [weighted estimate](../../lean/Counting/Interval/CriticalUpper.lean). Fix $c>0$ and $u\in\mathbb R$. For every $v>z/c+c\lambda/6-u$, eventually every family $S$ of $f$-admissible sets with $(1-c)D(A)\ge u$ throughout $S$ satisfies

$$
 |S|\le \exp(F+vB).
$$

Take $c=1,u=0$ for the total count. For the comparison, choose a coefficient strictly between $z+\lambda/6$ and $z-v$ and use Theorem 1a for the LM count.

### Locating the contribution of the perturbation

Fix $r>\lambda$, write $p_r=1+r/\ell^2$, $X=K/\ell^2$, and $L=\lfloor X\rfloor$. For all large $K$ the following three bounds hold simultaneously.

$$
\begin{aligned}
 f(x)&\le 3X &&(x<L),\\
 f(x)&\le p_r x &&(L\le x\le K),\\
 f(x)&\le p_{|r|} x &&(x>K).
\end{aligned}
$$

Indeed $f(x)\le2x$ eventually, so the finite exceptions fit under $3X$ eventually. For the [middle range](../../lean/Counting/Interval/CriticalBand.lean), choose $s$ strictly between $\lambda$ and $r$. The scaled error is at most $s$ for all $x\ge L$ eventually. On $[L,K]$ the ratio $\log x/\ell$ lies between $\log(X/2)/\ell$ and $1$, both tending to one. Hence $s\le r(\log x/\ell)^2$ uniformly, including for negative $r$. Beyond $K$ use $\log x\ge\ell$ and $|r|\ge r$.

Use the prices of Section 12, extended by zero outside $[1,2n]$. For $x\le K$ we have $H(x)\le 2K$ since $\beta K\ge4$ eventually. Thus $w(x)\le\log(1+2e^{\beta K})\le\beta K+2$. The [short range](../../lean/Counting/Interval/CriticalShort.lean) contributes at most $3X^2(\beta K+2)=o(B)$.

Put $J=\pi^2/12$ and

$$
 Q=\beta K\frac{K(K+1)}2-\frac{K(K-1)}4
       -\beta\frac{K(K+1)(2K+1)}6.
$$

The [two price sums](../../lean/Counting/Interval/CriticalCharge.lean) use the majorant $x\log(1+xe^{t-\beta x})+e^{-ax}/a$ for $xw(x)$. On $[1,K]$ its sum is at most $Q+K+KJ/\beta+a^{-2}$ by the weighted logarithm estimate of Section 8 and $\ell+t=\beta K$. On $(K,2n]$ it is at most $KJ/(\beta-3/K)+a^{-2}$. As $p_r$ is eventually positive we can extend the middle sum down to one. The [combined bound](../../lean/Counting/Interval/CriticalCost.lean) is

$$
\begin{aligned}
 \sum_{x=1}^{2n} f(x)w(x)
 &\le 3X^2(\beta K+2)+p_r(Q+K+KJ/\beta+a^{-2})\\
 &\quad +p_{|r|}(KJ/(\beta-3/K)+a^{-2}).
\end{aligned}
$$

In the prefix tree estimate replace $x-1$ by $f(x)$, keeping the same $h$ as in Section 12. The terms $\beta n+Q-h+3\log(n+1)$ are bounded above by $F-uB+(24+4c)K\ell$ using $3n\le(K+1)^3$. The two terms involving $J$ together contribute $(z/c+o(1))B$. Both height corrections are $o(B)$. The remaining perturbation has the exact normalization

$$
 \frac{(p_r-1)Q}{B}
 =r\left[\frac c6(1-K^{-2})-\frac{1-K^{-1}}{4\ell}\right].
$$

This is the source of the factor $1/6$. Choose $r$ close enough to $\lambda$ that $z/c+cr/6-u<v$, then use the [finite bound](../../lean/Counting/Interval/CriticalBound.lean) and its [limit](../../lean/Counting/Interval/CriticalRate.lean).

### Matching lower bound for all real perturbations

**Theorem 1d.** Under the hypothesis of Theorem 1c, for every real $\lambda$,

$$
 \log C_f(n)=F+\left(\frac{\pi^2+\lambda}{6}+o(1)\right)B.
$$

The [Lean limit](../../lean/Counting/LowerBounds/CriticalLimit.lean) includes $\lambda=-\pi^2$, where the coefficient vanishes. The hypothesis imposes no monotonicity and allows arbitrary changes at finitely many distances.

Write $x_+=\max(x,0)$ and $x_-=\min(x,0)$, so $x_-\le0$. Fix $r<\lambda$ and let $j$ denote an auxiliary integer scale. Write $l=\log j$, $c=1+r/l^2$, $\eta=l^{-3}$, $L=\lfloor j/l^2\rfloor$ and $g(i)=\min(f(i),2i)$. We first prove the following [uniform capacity bound](../../lean/Counting/LowerBounds/CriticalWide.lean) for all sufficiently large $j$.

$$
 (1+\eta)cx<g(i)\qquad(i\ge L,\ 0\le x\le\min(i,4j)).
$$

Take $r<u<v<\lambda$, choosing $u>0$ if $\lambda>0$. Eventually $(1+\eta)c<1+u/l^2<2$ since $c\to1$ and $\eta l^2\to0$. The scaled capacity error is greater than $v$ uniformly for $i\ge L$. When $\lambda\le0$, the maximum of $u(\log i/l)^2$ over $i\ge L$ occurs at $L$ and tends to $u$. Thus $u(\log i/l)^2<v$ and $f(i)>(1+u/l^2)i$ throughout this range. See the [negative case](../../lean/Counting/LowerBounds/CriticalFloor.lean). When $\lambda>0$, the same argument works up to $8j$ using $\log(8j)/l\to1$ at the upper endpoint. For $i>8j$ we have $g(i)\ge i>2x$, which suffices.

### A uniform limit on long-distance forecasts

Use the grid of Section 10 at scale $j$. Its parameters satisfy $k\le j\le k+s\le2j$. For $i\le k$, adjacency forces every occurrence to be a single gap. No gap is below $L$, and $cd_i\le ci<g(i)$ for each gap letter. For $i>k$ put $a_i=\min(i,4k)$. The uniform bound gives $(1+\eta)ca_i+1<g(i)+1$. We verify that $ca_i$ suffices as the forecast budget.

For $i<2k+2$ the short-distance argument is unchanged. For $i>2k+6s$ the candidate bound of Section 9 gives $c(2k+6s)\le ca_i$. In the remaining range use the [first failed distance](../../lean/Counting/LowerBounds/LayerFirstFailure.lean), with failure defined by reaching $g(i)+1$ hits. All smaller distances $d>k$ then have counts at most $g(d)\le 2d$. This doubles the bound on the number of exceptional suffixes in Section 9. The [revised estimate](../../lean/Counting/LowerBounds/LayerLongBudget.lean) is

$$
 c\left(2k+6s-\frac{k^2}{4(k+s)}\right)+\frac{12s(k+6s)}{k+s}\le2ck\le ca_i.
$$

Indeed $k^2/(4(k+s))\ge100s$, the last fraction is at most $36s$, and $c\ge1/2$. The exponential estimate now uses $a_i$ throughout, with $a_i\ge k$. The walk still uses the original transitions. In particular, grouping failures does not require conditional independence of distance counts.

### The span and the count at the auxiliary scale

Fix a grid with $b>2a^2D+r_+/3$. The [span estimate](../../lean/Counting/LowerBounds/CriticalExpense.lean) now requires only

$$
 (1+r_-/l^2)j^3/3\le n\le(j+1)^3/3.
$$

Indeed the cubic bound of Section 10 gives $M(T)+(2T+1)R^2D<j^3/3-r_+j^3/(3l^2)$ eventually. Multiplication by $c$ proves the strict span inequality, since $(1+r/l^2)(1-r_+/l^2)\le1+r_-/l^2$.

Keep $V,A,Z,P,U$ from Section 10 at scale $j$. Take $m=\lfloor c(j^2/2+V)\rfloor$. Since $3/4<c$ eventually, $9c\ge2c+4$, and hence

$$
 m+(2c+4)\eta A\le c(Z-9\eta A-1)+(2c+4)\eta A\le cZ.
$$

The error estimate still uses $ck/U\ge1/4$. Importantly, $m$ may exceed $Z$. Use $m\le cZ$ in both the penalty $mP/Z\le cP$ and the error $\varepsilon m\log U\le 2cU$. The [finite entropy bound](../../lean/Counting/LowerBounds/LayerFloor.lean) gives $\log C_f(n)\ge m l-cP-1-2cU$ since every $g$-admissible set is $f$-admissible. Define

$$
 V'=c(j^2/2+V)-1-j^2/2,\qquad
 Q' = c\left((k-2s)2RH_*-8s^2-6j\right)-(c-1)j^2/4.
$$

Writing $F(x)=x^2(\log x-1/2)/2$ and $B(x)=x^2/\log x$, the [finite construction](../../lean/Counting/LowerBounds/CriticalConstruct.lean) gives $\log C_f(n)\ge F(j)+V'l+Q'$ because $cj/4+1+2cU\le6cj$. The [two limits](../../lean/Counting/LowerBounds/CriticalReserve.lean) are

$$
 \frac{V'l}{B(j)}\longrightarrow a^2D-b+r/2,\qquad
 \frac{Q'}{B(j)}\longrightarrow 2aH_*.
$$

For $y<z$ choose a grid with $S=2aH_*-a^2D>y$ and set $b=2a^2D+\lambda_+/3+(S-y)/2$. Then eventually $\log C_f(n)>F(j)+(y-\lambda_+/3+r/2)B(j)$.

### Returning to the original scale

Let $h=-\lambda_-/3$ and $j=K+\lfloor hK/\ell^2\rfloor$. Then $j/K\to1$ and $\log j/\ell\to1$. If $r<0$ we have $(j-K)(\log j)^2/j\to h<-r/3$, so the [span test](../../lean/Counting/LowerBounds/CriticalSpan.lean) follows from

$$
 (j^3-K^3)/3\le(j-K)j^2\le -rj^3/(3(\log j)^2).
$$

For $r\ge0$ we have $j=K$. The upper restriction on $n$ follows in either case from $j\ge K$. Moreover $B(j)/B(K)\to1$ and eventually

$$
 F(j)-F(K)\ge (j-K)K(\ell-1/2).
$$

The right side divided by $B(K)$ tends to $h$. Hence every coefficient below $h+y-\lambda_+/3+r/2$ is [attained as a lower bound](../../lean/Counting/LowerBounds/CriticalLift.lean). For a given target choose $r<\lambda$ and $y<z$ sufficiently close to their endpoints before sending $n$ to infinity. The [resulting lower coefficient](../../lean/Counting/LowerBounds/CriticalLower.lean) is $-\lambda_-/3+z-\lambda_+/3+\lambda/2=z+\lambda/6$, as required.

## 14. A local count and a large deviation principle

**Theorem 2d.** Assume the critical profile of Theorem 1c with arbitrary real $\lambda$. Put $z=\pi^2/6$. Under the uniform distribution on the $C_f(n)$ admissible sets, define

$$
 X_n(A)=\frac{K^2/2-|A|}{W}+\lambda/6,\qquad
 I(x)=\begin{cases}(\sqrt{x}-\sqrt z)^2& x\ge0,\\
 +\infty& x<0.\end{cases}
$$

For every integer sequence $m=m(n)\ge0$ with $(K^2/2-m)/W\to d$ and $x=d+\lambda/6>0$, the number $C_{f,m}(n)$ of admissible sets with $m+1$ marks is eventually positive and

$$
 \log C_{f,m}(n)=F+(2\sqrt z\sqrt x-d+o(1))B,\qquad
 B^{-1}\log\Pr(|A|=m+1)\longrightarrow -I(x).
$$

In particular $d$ itself may be negative. The distribution of $X_n$ satisfies a large deviation principle at speed $B$ with good rate function $I$. Here are the precise exponential bounds formalized in Lean.

- For every [closed set](../../lean/Counting/LowerBounds/CriticalClosed.lean) $E$ and $0\le v<w$ such that $w\le I(x)$ throughout $E\cap[0,\infty)$, eventually $\Pr(X_n\in E)\le e^{-vB}$.
- For every [open set](../../lean/Counting/LowerBounds/CriticalOpen.lean) $G$, every $x\in G\cap[0,\infty)$ and every $v>I(x)$, eventually $\Pr(X_n\in G)\ge e^{-vB}$.

These formulations avoid taking logarithms of zero probabilities. They give the usual upper and lower bounds by approaching the respective infima. For each finite $v$ the sublevel set is closed in $[0,\infty)$ and lies in $[0,2v+2z]$ since $x\le2I(x)+2z$ for $x\ge0$. The [Lean formalization](../../lean/Counting/LowerBounds/CriticalLDP.lean) includes separate proofs of compactness and $B\to\infty$. In particular, for each $\varepsilon>0$ there is $v>0$ such that eventually

$$
 \Pr\left(\left||A|-\left(K^2/2-(z-\lambda/6)W\right)\right|\ge\varepsilon W\right)
 \le 2e^{-vB}.
$$

See the [concentration theorem](../../lean/Counting/LowerBounds/CriticalTypical.lean). At $x=0$ the open-set lower bound is a neighborhood statement. We make no assertion about feasibility at every prescribed integer size with limiting shifted deficit zero.

### Prescribing an integer size

Use $h=-\lambda_-/3$ and the raised scale $j$ of Section 13. Write $W(j)=j^2/(\log j)^2$. The [change of deficit](../../lean/Counting/LowerBounds/CriticalShift.lean) is

$$
 \frac{j^2/2-m}{W(j)}
 =\left(\frac{K^2/2-m}{W}+\frac{j-K}{K/\ell^2}\frac{j/K+1}{2}\right)
 \frac{(\log j/\ell)^2}{(j/K)^2}\longrightarrow d+h.
$$

Fix $t<2\sqrt z\sqrt x-d$. By [rescaling the grid](../../lean/Counting/LowerBounds/LayerRescale.lean) as in Section 12, obtain $a^2D<x$ and $2aH_*>t+d$. Choose

$$
 2(a^2D+\lambda/3-d)<r<\lambda,\qquad
 2a^2D+r_+/3<b<a^2D+d+h+r/2.
$$

The first interval is nonempty because $a^2D<d+\lambda/6$. For the second use $r_+\le\lambda_+$ and $h=-\lambda_-/3$. Thus $d+h+a^2D-b+r/2>0$. Adding the limits of the deficit and $V'/W(j)$ gives $m\le j^2/2+V'$ eventually. This permits the [prescribed-size construction](../../lean/Counting/LowerBounds/CriticalConstruct.lean) with the same span budget. Write $g(i)=\min(f(i),2i)$. Keeping the actual length in the entropy bound gives

$$
 \log\max(1,C_{g,m}(n))\ge F(j)+(m-j^2/2)\log j+Q'.
$$

The last two terms divided by $B(j)$ tend to $2aH_*-d-h>t-h$. Returning to scale $K$ gives the [strict lower bound](../../lean/Counting/LowerBounds/CriticalLocalLower.lean) $F+tB$. Taking $t=-d$ shows that the count is [eventually positive](../../lean/Counting/LowerBounds/CriticalPositive.lean), since $F-dB>0$ eventually. Every resulting set satisfies $f$.

For the upper bound take $c=\sqrt z/\sqrt x$ in Theorem 1c. On this slice $(1-c)D(A)\to(1-c)d$ because $W\to\infty$. Take $u$ arbitrarily close to this limit from below. The [upper coefficient](../../lean/Counting/LowerBounds/CriticalFixed.lean) becomes

$$
 z/c+c\lambda/6-(1-c)d=z/c+cx-d=2\sqrt z\sqrt x-d.
$$

Subtract Theorem 1d for the [single-size probability](../../lean/Counting/LowerBounds/CriticalPoint.lean).

### From single sizes to sets of deficits

If $(1-c)X_n\ge u$ on a family, the [tilted bound](../../lean/Counting/LowerBounds/CriticalTail.lean) and Theorem 1d give probability at most $e^{-vB}$ eventually for every $v<z+u-z/c$. The capacity terms cancel after shifting the deficit. For $y>0$ take $c=\sqrt z/\sqrt y$ and $u=(1-c)y$ to obtain this bound for $(y-z)(X_n-y)\ge0$ whenever $v<I(y)$.

For the closed-set bound split $E$ at $z$. To the right take $y=(\sqrt z+\sqrt q)^2$ with $v<q<w$. To the left, if $v<z$, take $y=(\sqrt z-\sqrt q)^2$ with $v<q<\min(w,z)$. These [two cuts](../../lean/Counting/LowerBounds/CriticalSides.lean) enclose the required parts of $E$ in the corresponding tails. If $v\ge z$, the set $E$ misses $[0,z]$ and by closedness its left part lies in $(-\infty,-\delta]$ for some $\delta>0$. Take $c=1+(v+1)/\delta$ and $u=(1-c)(-\delta)$ in the tilted bound. This gives the desired estimate even when $E$ contains only negative points.

Adding the two tail bounds gives a factor of two. First apply the argument with an intermediate exponent $v<u<w$, then use $\log 2\le(u-v)B$ eventually to obtain the stated bound.

For the open-set bound choose $y>x$ in $G$ sufficiently close to $x$ that $I(y)<v$. Put $d=y-\lambda/6$ and [round down](../../lean/Counting/LowerBounds/CriticalTarget.lean) $K^2/2-dW$ to get $m$. This expression is eventually positive and the rounding error divided by $W$ tends to zero. Every set of that size $m+1$ eventually has $X_n\in G$, so the single-size probability supplies the lower bound.

## 15. Counting in terms of the maximum number of marks

**Theorem 1e.** Assume $(f(i)-i)(\log i)^2/i\to\lambda\in\mathbb R$ and write $M=M_f(n)$ for the maximum cardinality of any $f$-admissible subset of $[0,n)$. Then

$$
 M=K^2/2+(\lambda/6+o(1))W
$$

and the count has the following expansion in terms of $M$ alone.

$$
 \log C_f(n)=\frac M2(\log(2M)-1)
   +\left(\frac{\pi^2}{6}+o(1)\right)\frac{4M}{\log(2M)}.
$$

Here $B=K^2/\log K$ and $W=K^2/(\log K)^2$ as before. For a uniformly chosen admissible set $A$, the typical shortfall $M-|A|$ is $(z+o(1))W$ in probability, independently of $\lambda$. More precisely, for every $\varepsilon>0$ there is $v>0$ such that eventually

$$
 \Pr\left(\left|\frac{M-|A|}{W}-z\right|\ge\varepsilon\right)\le 2e^{-vB}.
$$

For integers $m\ge0$ with $(M-m-1)/W\to x>0$ we also have $B^{-1}\log\Pr(|A|=m+1)\to-I(x)$. The result describes the count once the extremal size is known. It gives no algorithm for computing that size exactly.

### The extremal size

Take $r>\lambda$ and $X=K/(\log K)^2$. For any admissible $A$ the sum of its consecutive gaps is at most $n$, and there are at most $f(i)$ gaps of length $i$. Thus the [gap inequality](../../lean/Counting/LowerBounds/GapCeiling.lean) gives

$$
 K(|A|-1)\le n+\sum_{i=1}^K f(i)(K-i)
 \le n+\left(1+\frac r{(\log K)^2}\right)\frac{K^3-K}6+3X^2K.
$$

The last inequality follows from Section 13. Below $\lfloor X\rfloor$ use $f(i)\le3X$ and above that cutoff use $\sum_{i=1}^K i(K-i)=(K^3-K)/6$. Since $n\le(K+1)^3/3$, the [finite upper bound](../../lean/Counting/LowerBounds/CriticalCeiling.lean) is

$$
 |A|\le K^2/2+(r/6)W+3X^2+4K.
$$

Both error terms are $o(W)$. Conversely, for any $d>-\lambda/6$ take $m=\lfloor K^2/2-dW\rfloor$. Theorem 2d gives an admissible set with $m+1$ marks eventually. Letting $r$ decrease to $\lambda$ and $d$ decrease to $-\lambda/6$ proves the [maximum-size formula](../../lean/Counting/LowerBounds/CriticalMaximum.lean).

The difference between $(M-|A|)/W$ and $X_n(A)$ tends to zero uniformly in $A$. Apply the concentration bound with tolerance $\varepsilon/2$. For the single-size assertion, $(K^2/2-m)/W\to x-\lambda/6$ since $1/W\to0$. Both [shortfall estimates](../../lean/Counting/LowerBounds/CriticalDistance.lean) follow.

### Eliminating the perturbation parameter

Put $u=M-K^2/2$ and $H(M)=M(\log(2M)-1)/2$. Applying $\log t\le t-1$ to $t=2M/K^2$ and to its reciprocal gives the [two inequalities](../../lean/Counting/LowerBounds/CriticalIntrinsic.lean)

$$
 0\le H(M)-F-u\log K\le u^2/K^2.
$$

In fact the middle expression is $M(\log t-1+1/t)/2$. Now $u\log K/B\to\lambda/6$ and $u^2/(K^2B)\to0$. Moreover $t\to1$ and $\log(2M)=2\log K+\log t$, giving $4M/\log(2M)\sim B$. Subtraction from Theorem 1d gives the [expansion in terms of the maximum](../../lean/Counting/LowerBounds/CriticalUniversal.lean).

## 16. Weighted enumeration by number of marks

**Theorem 1f.** Under the assumptions of Theorem 1e put $z=\pi^2/6$, $\ell=\log K$, $B=K^2/\ell$ and $W=K^2/\ell^2$. Sum over all admissible subsets of $[0,n)$, including the empty set. Define

$$
 Z_n(y)=\sum_A y^{|A|},\qquad
 \mu_n(y)=\frac{\sum_A |A|y^{|A|}}{Z_n(y)}.
$$

For any real sequence $c_n\to c>0$ take $y_n=K^{c_n-1}$ for large $n$. Then

$$
 \log Z_n(y_n)=F+\frac{K^2}2\log y_n+
 \left(\frac zc+\frac{c\lambda}6+o(1)\right)B,
$$

$$
 \mu_n(y_n)=\frac{K^2}2+\left(\frac{\lambda}6-\frac z{c^2}+o(1)\right)W.
$$

For any real sequence $h_n\to h$ one also has

$$
 \log\frac{Z_n(y_n e^{h_n})}{Z_n(y_n)}
 =h_n\frac{K^2}2+\left[h\left(\frac{\lambda}6-\frac z{c^2}\right)+o(1)\right]W.
$$

In particular, for each fixed $y>0$,

$$
 \log\frac{Z_n(y)}{C_f(n)}
 =(\log y)\left[\frac{K^2}2+\left(\frac{\lambda}6-z\right)W\right]+o(W).
$$

The last estimate resolves a term lost by subtracting two expansions with errors $o(B)$. Its error is still logarithmic and need not tend to zero.

A smaller change in weight permits a relative estimate. If $h_n W\to t\in\mathbb R$, then

$$
 \frac{Z_n(y_n e^{h_n})}{Z_n(y_n)}
 =(1+o(1))\exp\left\{h_n\frac{K^2}2+t\left(\frac{\lambda}6-\frac z{c^2}\right)\right\}.
$$

This compares two weighted counts. It does not give a relative approximation to either count separately.

### The generating function

Write $P_n(t)=(\log Z_n(K^{t-1})-F-(t-1)\ell K^2/2)/B$ and $p(t)=z/t+t\lambda/6$. First fix $t>0$ and $r>\lambda$. Split the sum by cardinality $j$. With $D_j=(K^2/2-j)/W$, the tilted upper bound of Section 13 gives at most

$$
 \exp\{F+[z/t+tr/6+o(1)-(1-t)D_j]B\}
$$

sets in each class. The error is uniform in $j$ because the [finite bound](../../lean/Counting/LowerBounds/CriticalPolynomial.lean) uses the same rate for every class. Multiplication by $K^{(t-1)j}$ cancels the deficit term exactly after centering. Since $\log(n+1)=o(B)$, letting $r$ decrease to $\lambda$ gives the [upper bound](../../lean/Counting/LowerBounds/CriticalActivity.lean) $\limsup P_n(t)\le p(t)$.

For fixed $0<u<c<v$, eventually $u<c_n<v$. Each summand of $\exp(BP_n(t))$ is the exponential of an affine function of $t$, so its value at $c_n$ is bounded by the sum of its endpoint values. This [comparison](../../lean/Counting/LowerBounds/CriticalBracket.lean) costs at most $(\log 2)/B$ above the larger endpoint pressure. Let both endpoints approach $c$.

For the lower bound take $d=z/c^2-\lambda/6$ and $m=\lfloor K^2/2-dW\rfloor$. Retain just the sets of size $m+1$. Since $d+\lambda/6>0$, Theorem 2d applies. Their contribution gives

$$
 \liminf P_n(c_n)\ge 2\sqrt z\sqrt{d+\lambda/6}-d+(1-c)d=p(c).
$$

Here $D_{m+1}=D_m-1/W$. This proves the [moving parameter limit](../../lean/Counting/LowerBounds/CriticalPressure.lean).

### Means and changes of weight

Set $L_n(a)=\log Z_n(e^a)$. Under weights proportional to $e^{a|A|}$ the random variable $T=(b-a)|A|-(L_n(b)-L_n(a))$ satisfies $\mathbb E e^T=1$. Averaging $1+T\le e^T$ gives the [supporting inequality](../../lean/Counting/LowerBounds/CriticalSlope.lean)

$$
 (b-a)\mu_n(e^a)\le L_n(b)-L_n(a)\le (b-a)\mu_n(e^b),
$$

where the upper bound follows by interchanging $a,b$. Consequently $(\mu_n(y_n)-K^2/2)/W$ lies between the left and right secant slopes of $P_n$ through $c_n$ with endpoints $u,v$. For either endpoint $t$ the limiting slope is

$$
 \frac{p(t)-p(c)}{t-c}=\frac{\lambda}6-\frac z{tc}.
$$

Letting $u,v$ approach $c$ proves the [mean limit](../../lean/Counting/LowerBounds/CriticalMean.lean). Finally take $a=\log y_n$, $b=a+h_n$. The second weight corresponds to $c_n+h_n/\ell\to c$. Subtract $h_nK^2/2$ from all three terms of the supporting inequality and divide by $W$. Both bounds have the same limit, proving the [ratio formula](../../lean/Counting/LowerBounds/CriticalResponse.lean). Taking $c_n=1$ and $h_n=\log y$ yields the [fixed weight formula](../../lean/Counting/LowerBounds/CriticalFugacity.lean).

For the [relative estimate](../../lean/Counting/LowerBounds/CriticalRatio.lean), $h_nW\to t$ implies $h_n\to0$. Again subtract $h_nK^2/2$ in the supporting inequality, this time keeping the difference unscaled. Each bound is $h_nW$ times a centered mean divided by $W$, hence converges to $t(\lambda/6-z/c^2)$. Exponentiation gives the claim. The leading term retains $h_n$ because replacing it by $t/W$ can introduce an unbounded error in the exponent.

## Related notes

The [single-circuit note](single-circuit.md) gives an exact recurrence, the maximizing layer and a uniform relative error of order $\log K/K$. See the [Lean proof for rectangular arc partitions](../../lean/Probability/Circuits/PartitionLaw.lean) and [exact checks](../../tools/check_tree.py).

The [attainment proof](../../lean/Guides/attainment.md) bounds the number of oriented minimizers from below for sufficiently large sizes. [Williams](https://doi.org/10.5281/zenodo.24362078) treats the diameter question for all sizes.

[Exponential concentration on a single optimal ruler](../statistics/empirical.md) gives a tail bound for spatial averages of bounded tests of growing windows. For fixed tolerance the exceptional fraction is at most $2\exp(-c m/r)$. The [Lean proof](../../lean/Probability/Windows/Exponential.lean) covers arbitrary deterministic orientations and position-dependent tests against the exact rounded forecast.
