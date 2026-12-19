# Entropy at the exact minimum diameter

Companion to [Counting linear-multiplicity rulers](interval-rulers.md). Research draft, 20 December 2026. AI-generated mathematical work, not peer reviewed.

[Lean proof of the count](../../lean/Counting/Optimal/PointCount.lean) · [Random-start TV limit](../../lean/Probability/Windows/OrientationRule.lean) · [Joint TV with a distant prefix](../../lean/Probability/Windows/PastLimit.lean) · [Counting proof guide](../../lean/Guides/attainment.md) · [Integral comparison](../../lean/Guides/rounding.md)

## Result and scope

The [truncation theorem](relative-transfer.md) uses the count below to give an asymptotic equivalent by a shorter recurrence.

An LM ruler is a finite set of integers in which each positive difference $d$ has at most $d-1$ representations. Write $L(n)$ for the minimum diameter of an $n$-mark LM ruler and $E(n)$ for the number attaining that diameter up to translation and reflection. This is the fixed-size interpretation of the second counting question in [Gupta and O'Bryant, Section 7, Problem 5](https://arxiv.org/abs/2605.14229v2).

**Theorem 3.** With $m=n-1\to\infty$,

$$
 \log E(n)=\frac m2(\log(2m)-1)+O(m^{37/40}).
$$

Moreover the local gap law of Theorem 2 of the companion holds for uniform diameter minimizers, with normalization $\sqrt{2m}$, even if one chooses a representative orientation arbitrarily for each reflection class.

The error bound concerns the logarithm of $E(n)$. The proof constructs exponentially many rulers attaining the greedy diameter for every sufficiently large $n$. The [exact diameter result of Williams](https://doi.org/10.5281/zenodo.24362078) treats every size. See also the [Lean archive by Ivers](https://doi.org/10.5281/zenodo.25140821) for Problem 7. We have not independently rebuilt that archive. Our large-size counting argument does not use either external proof.

Write $m=K(K+1)/2+t$, $0\le t\le K$. The cheapest possible gap inventory consists of $i$ copies of $i+1$ for $1\le i\le K$, then $t$ copies of $K+2$. Indeed each single gap uses one representation of its own length. Its cost is

$$
 D=K(K+1)(K+2)/3+t(K+2).
$$

We prove attainment at the same time as a lower bound on the number of minimizing words. For the upper bound we use a reference chain on letters. This gives an explicit error term and supplies the relative entropy estimate for the window theorem.

## 1. Balanced graph and random circuits

Use letters $i$ of weight $w(i)=i+1$. On $1,\ldots,K$ include each arc $i\to j$ with $i+j>K$, loops included. If $t>0$, introduce letter $v=K+1$ and replace each of the $t$ arcs

$$
 i\to K+1-i,\qquad 1\le i\le t,
$$

by $i\to v\to K+1-i$. The graph is simple as a directed graph, with equal indegree and outdegree $b_i=i$ at every old vertex and $b_v=t$ when present. There are $m$ arcs. Adjacent weights sum to at least $K+3$.


**Randomizing the arc counts.** The simple graph will serve as the *base graph*. To recover the entropy lost by prescribing every adjacent pair exactly once, put $U=\lfloor K^{17/20}\rfloor$ and $b=\lfloor K^{2/5}\rfloor$. Partition the old rows and columns into consecutive blocks of size $b$, leaving incomplete blocks alone. Randomize a full square of blocks only when every cell $(i,j)$ has

$$
 U<i,j<K,\qquad i+j>K+1+U.
$$

All other cells stay fixed. In each selected square give each row $b$ outgoing slots and each column $b$ incoming slots, and match the $b^2$ slots on the two sides by a uniform bijection, independently between squares. Let $A_{ij}$ count arcs, distinguished by labels when doing probability calculations. Both degrees and the adjacent weight lower bound are unchanged. The loop at $K$ remains unique. If there are $p$ selected squares, $pb^2=m-o(m)$, since only $O(K(U+b+1))$ base arcs are outside the squares.

**Pairings, routings and the root.** At each vertex independently choose a bijection from its incoming to its outgoing slots. Following the pairing and routing gives a permutation of the outgoing slots. We require a single circuit and start at the distinguished loop. [The determinant calculation](../../lean/README.md#single-circuit-probability) averages the rooted tree count over the square pairings. The full and partial layer formulas in [AllLayers](../../lean/Probability/Circuits/AllLayers.lean) imply a probability of at least $1/(2K^2)$ for a readable circuit. This bound is for the full experiment. All bounds on violations below are joint bounds including readability.

## 2. Short sums

Take $K\ge30$ and $\log K\ge12\,000\,000$. The [short-distance proof](../../lean/Guides/attainment.md#short-distance-proof) uses exact degrees through $K+2$. At $K+3+u$, $0\le u\le U$, it reduces failure to an excess of matching hits. Swapping images of two inputs gives a forward and reverse count of the switches. The number of hits can change by two, which is accounted for in [MatchSwitch](../../lean/Probability/Paths/MatchSwitch.lean). [ScaledShort](../../lean/Counting/Optimal/ScaledShort.lean) gives the bound $1/(K^3(U+1))$ at each distance.

## 3. Intermediate sums via disjoint paths

Use $q$ for the maximum path length, $r$ for the number of selected paths, $B$ for the degree cutoff and $z$ for the number of outgoing slots at vertices below the cutoff. Let $W$ be the sum of base path weights for distance $d$, as defined in the [joint counting argument](../../lean/Guides/tour-hits.md). A circuit with $d$ hits has at least $\max(0,d-qz-2qr)$ eligible starts at each selection. Exposing disjoint paths costs falling factorials for the pairings and the routings. If $(rq)^2<\min(b^2,B)$ the joint probability is bounded by

$$
\frac{W^r}{\max(0,d-qz-2qr)^r(1-(rq)^2/b^2)(1-(rq)^2/B)}
$$

whenever the denominator is positive. [The strict mass estimate](../../lean/Guides/tour-hits.md#a-strict-bound-on-the-base-path-mass) bounds $W$ by averaging the reversed base walk, retaining a strict saving after the loss of low-degree starts. The proof never multiplies probabilities for overlapping paths.

## 4. Long sums via random exit lists

[The long-distance proof](../../lean/README.md#long-distances-in-part-ii) injects violating single circuits into violating exit lists. Given a pairing with arc multiplicities at most $M$, the joint probability for any $d\ge D>K+1$ is bounded by

$$
2\exp(-D+(e-1)2M|V|(1+\log K)).
$$

A switching estimate removes the multiplicity restriction at cost $|V|^2/(M+1)!$. The proof uses $M=\lceil2\log K\rceil$ and $D\ge20K(\log K)^2$. [AboveShort](../../lean/Counting/Optimal/AboveShort.lean) combines both ranges above $K+3+U$ at cost at most $7/K^4$. Summing all violations costs at most $2/K^3$. Subtraction from the circuit bound gives [success probability at least $1/(4K^2)$](../../lean/Counting/Optimal/AllDistances.lean).

## 5. Count

Write $W(h)=\prod_z|h^{-1}(z)|!$ for a map between finite sets. There are $W(\mathrm{col})W(\mathrm{src})$ experiments. A readable word fixes the sequence of sources and destinations and thus the block at each position. [TourFiber](../../lean/Probability/Euler/TourFiber.lean) counts its preimages as $W(\mathrm{outColor})W(\mathrm{inColor})$, where each color records the vertex and block on that side. Consequently the number of oriented good words is at least the ratio of these products divided by $4K^2$. Passing to reflection classes loses at most another factor two.

The [entropy calculation](../../lean/Guides/attainment.md#counting-all-minimizers) charges the exterior arcs separately. The full squares contribute at least $1-2(1+\log b)/b$ per arc to the log product difference. This cancels the leading loss in the row estimate. The reference chain starts uniformly and chooses successors of $i$ uniformly from $[\max(1,K-i),K+1]$. [RulerEntropy.likelihood](../../lean/Counting/Optimal/RulerEntropy.lean) bounds the probability of every attaining word below by the reciprocal of a common denominator. The log of this denominator exceeds $\log E(n)$ by at most $40K^{37/20}$. [PointCount](../../lean/Counting/Optimal/PointCount.lean) converts the resulting estimate to the stated point-set count, with absolute logarithmic error at most $120m^{37/40}$. The [empirical theorem](../statistics/empirical.md) proves the fixed-test assertion for each choice of orientation.

## 6. A growing window in total variation

The error term yields more than the fixed-window limit. Use the stationary continuous chain $(Y_j)$ of Theorem 2. Choose a uniform minimizing class with any fixed orientation rule, and write its letters as $X_j$ (gap minus one). Independently choose a uniform start $I$ in $[1,m-r+1]$.

**Theorem 4.** For $1\le r=o(m^{3/40})$, the total variation distance between the following two laws tends to zero.

* $(I,X_I,\ldots,X_{I+r-1})$,
* $(I,\lceil(K+1)Y_1\rceil,\ldots,\lceil(K+1)Y_r\rceil)$ with $I$ independent of the chain.

In fact the same conclusion holds if the prefix ending $\lceil C\log m\rceil$ steps before the window is included on both sides, drawn jointly with $I$ as in the ruler experiment and independently of the comparison chain. Here $C>0$ is any fixed constant. Take an empty prefix when necessary. Thus even the conditional window law given this distant past is close on average.

**Proof.** Denote the word law by $\mu$ and the upper-bound chain from Section 5 by $Q$, with successors uniform on $[\max(1,K-i),K+1]$. The pointwise probability bound and Theorem 3 give the relative entropy estimate

$$
 D_{\mathrm{KL}}(\mu\Vert Q)=\mathbb E_\mu[-\log Q(X)]-\log E(n)=O(m^{37/40}).
$$

Let $e_j$ be the expected relative entropy of the conditional law of letter $j$ given its past against the corresponding transition of $Q$ (initial law at $j=1$). By the chain rule the $e_j$ sum to this bound. Put $s=\lceil C\log m\rceil$. Ignore the first $s+1$ starts at cost $O((s+1)/m)$. For each other start $i$, condition on letters through $i-s$, and compare the following $s+r-1$ steps to a fresh run of $Q$ from the current letter. Their expected conditional relative entropy is $\sum_{j=i-s+1}^{i+r-1}e_j$. Averaging over starts counts each term at most $r+s$ times. Pinsker's inequality, Jensen's inequality and projection to the last $r$ letters bound the average total variation error by

$$
 O\left(\sqrt{(r+s)m^{-3/40}}\right).
$$

The reference chain has a two-step minorization of mass $1/4$. [Mixing](../../lean/Probability/Markov/Mixing.lean) bounds the remaining error from the initial state by $(3/4)^{\lfloor s/2\rfloor}$. To compare stationary paths with the rounded continuous law, retain the edges whose full bin rectangles lie in the allowed triangle. On such paths the iterated continuous integral dominates the discrete path mass. The discarded boundary paths and the single-letter case give [total variation at most $6r/(K+1)$](../../lean/Guides/rounding.md). [OrientationRule](../../lean/Probability/Windows/OrientationRule.lean) transfers the averaged conditional estimate and the random-start window limit to point sets and arbitrary representatives.

For a start $i$ indexed from one, retain the prefix of length $\max(0,i-s)$. The two experiments give each start and prefix the same probability. On a positive-mass prefix, factor this common weight out of the absolute differences in the TV sum. The remaining sum is the conditional window TV against the rounded target. On a zero-mass prefix all continuation weights vanish by nonnegativity. For $i\le s$ the whole contribution at this start is at most $1/(m-r+1)$. [PastWindow](../../lean/Probability/Markov/PastWindow.lean) proves this bound for the joint law on triples of starts, prefixes and windows. [PastLimit](../../lean/Probability/Windows/PastLimit.lean) proves that its total variation distance to the comparison law tends to zero. $\square$

The [earlier proof](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/optimal.md) includes alternative arguments using regularity events and a stepwise coupling. The present proof uses the averaged determinant and the whole-path integral comparison.
