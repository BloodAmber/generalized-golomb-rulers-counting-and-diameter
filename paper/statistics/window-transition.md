# Total variation of empirical gap windows on one interval ruler

AI-generated research draft, not peer reviewed. [Poisson law](pair-occupancy.md) · [Window estimates](../../lean/Guides/windows.md) · [Lean proof of the critical case](../../lean/Probability/Pairs/PairProbability.lean)

## The three regimes

Choose a ruler uniformly from the subsets of $\{0,\ldots,n-1\}$ in which each positive difference $d$ occurs at most $f(d)$ times. Suppose $f(d)=cd+O(d^{1-\alpha})$ for $c,\alpha>0$. Write $K=\lfloor(3n/c)^{1/3}\rfloor$. On the sampled ruler $A$, give equal mass to every complete window of $r$ consecutive gaps, counting repeated windows with multiplicity. Call this law $P_{A,r}$. When no window fits, put unit mass at the all-zero word.

For comparison let $Y_1$ have density $2x$ on $(0,1]$ and use the recursion $Y_{i+1}=1-Y_i+Y_i U_i$ with fresh independent uniform seeds. Write $Q_{K,r}$ for the joint law of $\lceil(K+1)Y_i\rceil$ for $1\le i\le r$.

**Theorem.** The TV distance $d_{\mathrm{TV}}(P_{A,r},Q_{K,r})$ has the following limits.

| Length | Limit | Guarantee |
| --- | --- | --- |
| $r=1$ | $0$ | [FullEvent](../../lean/Probability/Windows/FullEvent.lean) gives exponentially small exceptional fractions. |
| $r=2$ | $e^{-c}c^{\lfloor c\rfloor}/\lfloor c\rfloor!$ | [PairProbability](../../lean/Probability/Pairs/PairProbability.lean) gives exponentially small exceptional fractions. |
| $r\ge3$ | $1$ | [LongSupport](../../lean/Probability/Windows/LongSupport.lean) gives uniform convergence over all admissible rulers and all such lengths. |

At each fixed positive tolerance the exceptional fraction in the first two rows is at most $C e^{-aK^2}$ for some $a>0$ and finite $C$. The third row needs only the upper capacity bound. For $c=1$ the three limits are $0$, $1/e$ and $1$.

Here the distance is computed **before** averaging over rulers. For the law obtained by first averaging over rulers, [IntervalMarginal](../../lean/Probability/Windows/IntervalMarginal.lean) proves TV convergence to the rounded law throughout $1\le r=o(\sqrt{\log K})$.

## One exceptional set for all lengths

Use the same ruler $A$ at every length. Let $\ell_c(r)$ be the corresponding entry in the limit column. For any fixed $\varepsilon>0$ there are $a>0$ and $C\ge0$ such that, eventually,

$$
 \Pr\!\left(\exists r\ge1:\left|d_{\mathrm{TV}}(P_{A,r},Q_{K,r})-\ell_c(r)\right|
       \ge\varepsilon\right)\le C e^{-aK^2}.
$$

[WindowSup](../../lean/Probability/Windows/WindowSup.lean) defines TV as the supremum over **all** events in the space of length-$r$ words with nonnegative integer entries. It proves the complement identity and the range $[0,1]$ for every positive length. At length two, write $E$ for the grid of positive pairs with both coordinates at most $K+1$. For any event $S$, intersecting it with $E$ preserves its reference probability and can only decrease its empirical probability. Thus the signed difference $Q(S)-P(S)$ is bounded by the sum of the positive deficits on $E$. The same bound for $S^c$ controls its absolute value. The set of grid points where the deficit is nonnegative attains the bound. [PairInside](../../lean/Probability/Pairs/PairInside.lean) proves the exact empirical mass of $S\cap E$ by summing the indicators of complete windows in their original order. When no pair fits, this intersection has zero empirical mass, since the fallback pair is outside $E$. [PairSup](../../lean/Probability/Pairs/PairSup.lean) then proves that the supremum equals the deficit sum.

For one gap, failure at tolerance $\varepsilon$ implies an exception in the event bound at tolerance $\varepsilon/2$. At length two use the exact identity above. For every length at least three, the common support estimate below rules out failure for every ruler once $n$ is large enough. Adding just the first two exceptional fractions and taking the smaller decay rate proves the simultaneous statement. See [the Lean theorem](../../lean/Probability/Windows/WindowTransition.lean), `RulerInterval.all_lengths_tv`. Rebuild with `python lean/rebuild.py PATH_TO_MATHLIB WindowTransition`.

## One gap

The target has only $K+1$ possible gap values. Reserve a separate label for gaps above $K+1$ and apply the simultaneous estimate to all subsets of labels. The [one-gap proof](../../lean/Guides/windows.md#full-empirical-tv-at-length-one) sandwiches an arbitrary event between two unions of label classes of equal target mass.

## Two gaps

Use the ordered pair set $E_K$, its cardinality $Z$ and the count histogram $H_A$ from the [Poisson theorem](pair-occupancy.md). Write $m$ for the number of gaps, $L=\max(m-1,0)$ for the number of adjacent positions and $\tau=L/Z$.

[PairDensity](../../lean/Probability/Pairs/PairDensity.lean) shows that $\tau$ tends to $c$ outside exponentially small exceptional fractions. Indeed $m/K^2$ tends to $c/2$ by the gap estimate, and
$$
 (K+1)^2\le 2Z\le(K+1)(K+6).
$$
The upper bound pairs each row with its reversed index and uses $d_i=\min(i+2,K+1)$.

First replace $Q_{K,2}$ by the stationary discrete reference law $D$. This costs at most $24/(K+1)$ in the distance by [PairDeficit](../../lean/Probability/Pairs/PairDeficit.lean). In detail, the sum of positive deficits changes by at most the sum of the absolute changes of the target masses. The latter equals twice the [rounded TV bound](../../lean/Probability/Markov/RoundedTV.lean). All empirical mass outside the target grid may be combined into a single extra state, since the target gives it mass zero. [PairProbability](../../lean/Probability/Pairs/PairProbability.lean) verifies that the completed laws are probability distributions and that the deficit sum agrees with half their absolute difference sum. [PairIndex](../../lean/Probability/Pairs/PairIndex.lean) counts positions in their original order.

Stationary mass $d_i/Z$ times transition probability $1/d_i$ gives $D(i,j)=1/Z$ on $E_K$ and zero elsewhere. Thus for $L>0$,

$$
 d_{\mathrm{TV}}(P_{A,2},D)
 =\sum_{(i,j)\in E_K}\left(\frac1Z-\frac{N_{ij}}L\right)_+
 =\sum_{k\ge0}H_A(k)(1-k/\tau)_+.
$$

[PairOverlap](../../lean/Probability/Pairs/PairOverlap.lean) proves this by grouping equal counts. Take $J=\lfloor c\rfloor$. Eventually $0<\tau<J+1$ outside an exponentially small exceptional fraction. Only $0\le k\le J$ can contribute. Each $H_A(k)$ tends to $p_k=e^{-c}c^k/k!$ in the same sense. By continuity the limit equals
$$
 \sum_{k=0}^{J} p_k(1-k/c)=p_J,
$$
since $k p_k/c=p_{k-1}$ for $k\ge1$. At integer $c$ the last term in the sum is zero, so the same argument applies at the boundary. [PairWindowLimit](../../lean/Probability/Pairs/PairWindowLimit.lean) formalizes the limit and telescoping calculation. [PairProbability](../../lean/Probability/Pairs/PairProbability.lean) states the final bound directly in TV.

## Three or more gaps

For any fixed ruler take the event that the first three letters of a window belong to the set of triples seen on that ruler, augmented by the zero vector. Its empirical probability is one for every $r\ge3$, including the fallback case. [RoundedPrefix](../../lean/Probability/Markov/RoundedPrefix.lean) sums over every possible suffix inside the defining integrals, giving the same three-letter law for every such $r$. This uses [normalization of the future-bin integrals](../../lean/Probability/Markov/BinMass.lean) and two applications of linearity inside the transition integrals. The [triple support estimate](../../lean/Guides/windows.md#separation-at-length-three) bounds its target probability by
$$
 \sqrt{\frac{4(c/2+3)}{K+1}}+\frac{36}{K+1}
$$
for all sufficiently large $n$, uniformly in the ruler. [LongSupport](../../lean/Probability/Windows/LongSupport.lean) proves the simultaneous statement. $\square$
