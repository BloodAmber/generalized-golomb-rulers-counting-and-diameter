# A truncated chain for interval enumeration

[LinearCount](../Counting/Interval/LinearCount.lean) proves Theorem 1 in the full power-saving regime. At positive distances $i$, assume $f(i)=ci+O(i^{1-\alpha})$ for $c,\alpha>0$. The two one-sided hypotheses in Lean can have different constants and exponents. The upper bound is in the [interval guide](interval.md). This note explains the lower bound and the gap-count part of Theorem 2.

Put $K=\lfloor(3n/c)^{1/3}\rfloor$. The result for all subsets of the interval is

$$
\log C_f(n)=\frac{cK^2}{2}\left(\log K-\frac12\right)+o(K^2).
$$

## Building the law

Take $D=[L,K]\cap\mathbb Z$, $1\le L$ and $2L\le K+1$. Join $i,j$ when $i+j>K$, allowing loops. A row has $d_i=\min(i,K+1-L)$ neighbors. The walk starts with probabilities $d_i/Z$, where $Z=\sum_{i\in D}d_i$, and moves uniformly among neighbors. [TruncatedKernel](../Probability/Markov/TruncatedKernel.lean) identifies the kernel with the symmetric scaling used by the window estimates. [PathLaw](../Counting/LowerBounds/PathLaw.lean) constructs the finite word space, proves normalization and checks adjacency on its positive support.

The common neighbors of $i,j$ form a terminal interval of size $\min(d_i,d_j)$. Each contributes at least $1/(d_i K)$ to $P^2(i,j)$. Thus [DegreeMix](../Probability/Markov/DegreeMix.lean) gives $P^2(i,j)\ge d_j/K^2$.

## Controlling all visit counts

Let $N_i$ be the visits in a word of length $m$, and $B_j=\sum_i N_iP(i,j)$. Fix $\eta>0$ with $\eta L\ge1$. Except for mass at most $|D|\exp(-\eta L\log(1+\eta))$, simultaneously

$$
N_j\le(1+\eta) B_j+2\eta d_j.
$$

Indeed, for $t=\log(1+\eta)$ the exponential factor for a transition from $y$ to $x$ is $\exp(t\mathbf1_{x=j}-\eta P(y,j))$. Its conditional mean is at most one by $1+z\le e^z$. The first visit costs at most one, the compensator omits the last row and $t(1+\eta)\ge\eta$. [VisitTilt](../Probability/Concentration/VisitTilt.lean) and [VisitTail](../Probability/Concentration/VisitTail.lean) implement this argument on the prefix tree.

By reversibility $v_i=N_i/d_i$ satisfies $v\le Pv+e$ with $e=\eta\max v+2\eta$. At a maximizing state $x$, put $U=v_x$. Then $U-(P^2v)_x\le2e$. The two-step lower bound gives

$$
UZ-m\le 2K^2(\eta U+2\eta).
$$

Consequently [VisitBound](../Counting/LowerBounds/VisitBound.lean) gives $N_i\le q d_i$ whenever $Z>2\eta K^2$ and $m+(2q+4)\eta K^2\le qZ$.

## Overlapping windows

For a distance $a>K$, bound the mass of words with those visit limits and more than $(1+\eta)qa+1$ occurrences of $a$. The estimates apply the original kernel at every prefix. Only the final selected words have to satisfy the visit limits.

* For $K<a<2(K+1)$, only pairs and triples can contribute. Count complete three-letter windows and allow one extra final pair. [VisitCost](../Counting/LowerBounds/VisitCost.lean) bounds the sum of the conditional start means by $qK$ using the short-sum cancellation. [WindowTail](../Probability/Concentration/WindowTail.lean) uses the opening and closing factors of the [window potential](../Probability/Concentration/WindowPotential.lean) to handle shared letters.
* For $a\ge2(K+1)$, at most two candidate endings are possible at each step. The sum of the bounds $2/d_i$ along the word is at most $2qK$. [InventoryTail](../Probability/Concentration/InventoryTail.lean) applies the one-step exponential estimate.

In both cases [VisitDistances](../Counting/LowerBounds/VisitDistances.lean) bounds the mass by $\exp(-((1+\eta)\log(1+\eta)-\eta)qK/2)$. [PathGood](../Counting/LowerBounds/PathGood.lean) sums these exceptions over the required distances. For $a\le K$ only individual letters contribute.

## From mass to sets

The diameter is at most $q\sum_{i=1}^K i^2$. If this is strictly below $n$ and $f(i)\ge(1+\eta)qi+1$ for $i\ge L$, [PathSets](../Counting/LowerBounds/PathSets.lean) gives an admissible set by taking partial sums starting at zero. This map is injective on positive words.

The probability of a word is at most $K\exp(-\sum_i N_i\log d_i)$, accounting for the missing transition out of its last state. By [DegreeEntropy](../Counting/LowerBounds/DegreeEntropy.lean),

$$
\sum_{i\in D}d_i\log(K/d_i)\le K(K+1)/4+KL.
$$

Here $d_i\log(i/d_i)\le i-d_i\le L$, and the remaining sum telescopes using $\log(1+1/i)\le1/i$. If the two exception bounds together are at most $1/2$, [FiniteLower](../Counting/LowerBounds/FiniteLower.lean) yields

$$
\log C_f(n)\ge m\log K-q(K(K+1)/4+KL)-\log(2K).
$$

[LowerEnvelope](../Counting/LowerBounds/LowerEnvelope.lean) and [LowerParameters](../Counting/LowerBounds/LowerParameters.lean) choose $L=\lceil K^{1/2}\rceil$, $\gamma=\min(\alpha/4,1/8)$, $\eta=K^{-\gamma}$. Let $q=c-(3c+3)\eta$ and $m=1+\lfloor(c/2-(10c+10)\eta)K^2\rfloor$. [LowerSlack](../Counting/LowerBounds/LowerSlack.lean) verifies the strict diameter inequality and both budgets. [LowerScale](../Counting/LowerBounds/LowerScale.lean) bounds the error by $(20c+20)\eta K^2(\log K+1)$.

## Gap count

For $N=cK^2/2$, [GapLimit](../Counting/Interval/GapLimit.lean) proves that the uniform fraction with $|\#\mathrm{gaps}-N|>\varepsilon N$ is eventually at most $\exp(-\varepsilon cK^2\log K/4)$ for each $\varepsilon>0$. The empty set has zero gaps. [GapCeiling](../Counting/LowerBounds/GapCeiling.lean) uses the deterministic inequality $K\#\mathrm{gaps}\le n+\sum_{i\le K}(K-i)f(i)$. For the lower tail, [IntervalShort](../Counting/Interval/IntervalShort.lean) bounds all subsets with at most $m$ gaps by $K^{m+1}(1+1/K)^n$ and compares with Theorem 1.

Run `python lean/rebuild.py PATH_TO_MATHLIB GapLimit` to check both proofs. This file covers the number of gaps in Theorem 2. See the [empirical window proof](windows.md) for the continuous test assertion.
