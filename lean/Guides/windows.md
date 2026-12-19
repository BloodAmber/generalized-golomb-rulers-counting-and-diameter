# Empirical windows in a uniformly chosen interval ruler

[IntervalProbability](../Probability/Windows/IntervalProbability.lean) gives the two probability limits in Theorem 2. [IntervalWindows](../Probability/Windows/IntervalWindows.lean) gives the exponential bound in cardinality form. The proof works with the same assumptions as [Theorem 1](../Counting/Interval/LinearCount.lean). The interval ensemble includes all distinct translates, both orientations when distinct, singletons and the empty set.

Let $K=\lfloor(3n/c)^{1/3}\rfloor$. For $m$ consecutive gaps $g_0,\ldots,g_{m-1}$, a fixed positive length $r$ and a bounded continuous function $u$ on $[0,\infty)^r$, use the statistic

$$
A_u(g)=\frac1{m-r+1}\sum_{i=0}^{m-r}u(g_i/K,\ldots,g_{i+r-1}/K).
$$

[WindowIdentity](../Probability/Windows/WindowIdentity.lean) identifies the implementation with this sum for any positive gap list reconstructing the sorted set. Sets with $m<r$ are counted as exceptions. The limit $\mu_r$ is the law of a trajectory with initial density $2x$ on $(0,1]$ and update $x\mapsto1-x+xU$ with a fresh independent uniform seed. See [ChainSeed](../Probability/Markov/ChainSeed.lean) for the construction and [StationaryChain](../Probability/Markov/StationaryChain.lean) for invariance. In the final theorem the natural-number parameter is $r-1$.

For every $\varepsilon>0$ and each such $u$, some $a>0$ makes the fraction of exceptions at most $3\exp(-aK^2)$ for all sufficiently large $n$. The event for $m\ge r$ is $|A_u-\int u\,d\mu_r|>\varepsilon$. This is a test-by-test statement. It does not assert simultaneous accuracy for all tests on an individual set.

## Comparing a weighted row

Use the [distance prices](interval.md), and write $T_y(x)=H(x)\exp(-\beta x-w(x)-w(x+y))$. Map a positive letter to its value clipped at $K+1$. In Lean the reference states have zero-based indices. Let $P$ select uniformly among letters $z\in[1,K+1]$ with $y+z\ge K$, using the clipped previous letter. For $0\le G\le 2$ with $PG(y)=1$, [RowComparison](../Counting/LowerBounds/RowComparison.lean) proves

$$
\sum_{x=1}^n T_y(x) G(x) \le H(y).
$$

Every central letter $x\le K<x+y$ is a distinct reference successor. Nonnegativity and the normalized row average bound the central contribution by $e^{-\delta}$ times the reference degree, at most $(\min(y,K)+3)e^{-\delta}$. The two outer ranges cost at most $10/\beta$ after multiplication by $G$. The [row allowance](interval.md) covers their sum with the central contribution.

## From predictions to counts

Allow $F$ to depend on the full previously generated history and satisfy $|F|\le1$. The increment is $D=F-PF$. Apply the row comparison with $G=1+tD$. This has reference mean one and lies in $[0,2]$. [RowBet](../Probability/Concentration/RowBet.lean) bounds the row with the factor $e^{tD}$ by $H(y)e^{8t^2+2\delta}$ for $0\le t\le1/4$, using $e^{v-2v^2}\le1+v$ for $v\ge-1/2$. [IntervalBet](../Probability/Concentration/IntervalBet.lean) iterates this estimate on a prefix tree. If $t\sum D-m(8t^2+2\delta)\ge b$ on every selected word, the count at length $m$ is at most

$$
K\exp\left(\beta n+\sum_{i\le K} f(i)w(i)-b\right).
$$

[IntervalFamily](../Counting/Interval/IntervalFamily.lean) restores the starting point and sums over lengths. [FamilyRate](../Counting/LowerBounds/FamilyRate.lean) compares with the full count. No independence assumption on overlapping windows is needed.

## Recovering the continuous forecast

Normalize $|u|\le1$. Let $B$ evaluate the most recent complete window, returning zero before the first one. Let $P$ act on histories by appending one reference step. For $p=r+s$, define $V=\sum_{j=0}^{p-1}P^j B$. Then $V-PV=B-P^pB$ and $|V|\le p$. [ForecastSum](../Probability/Windows/ForecastSum.lean) uses the test $V/p$ and telescopes along every actual history, with boundary error at most $2p$ before division.

[HorizonLaw](../Probability/Markov/HorizonLaw.lean) compares $P^pB$ with the expectation under the rounded continuous law. The error is bounded by $2((3/4)^{\lfloor(s+1)/2\rfloor}+6r/(K+1))$. [IntervalForecast](../Probability/Windows/IntervalForecast.lean) checks convergence of the rounded expectation by uniform continuity on a compact box. Large observed gaps are allowed and the row comparison uses boundedness on their whole range.

Choose $s$ first and then $K$ sufficiently large. An upper deviation forces $\sum D\ge m\varepsilon/(2p)$ once $m$ is large. [WindowUpper](../Probability/Windows/WindowUpper.lean) takes $t=\min(1/4,\varepsilon/(32p))$ and $\delta=t^2/4$. [WindowDeviation](../Probability/Windows/WindowDeviation.lean) applies the same estimate to the negative test and uses [GapLimit](../Counting/Interval/GapLimit.lean) for $m<cK^2/4$. The three exceptional fractions give the displayed bound. The normalization by a general positive bound on $|u|$ is handled in [IntervalWindows](../Probability/Windows/IntervalWindows.lean).

[NonnegativeTest](../Probability/Windows/NonnegativeTest.lean) extends a test by clipping each coordinate below at zero. The extension agrees with the original on all observed gaps and almost surely under the comparison law. Thus the probability limit and tail estimate only require boundedness and continuity on the nonnegative orthant.

Run `python lean/rebuild.py PATH_TO_MATHLIB NonnegativeTest` with the [pinned toolchain](../README.md).

## Growing windows of integer gaps

Use the same interval ensemble and hypotheses as in Theorem 2. Let $Y$ have law $\mu_r$ and write $V_j=\lceil(K+1)Y_j\rceil$. For $u:\mathbb N^r\to[-1,1]$, let $b=\mathbb E u(V)$ and let $A$ average $u$ over the $m-r+1$ windows of the **unscaled** gaps. A set with fewer than $r$ gaps is always exceptional. The test can depend on $n$ and $r$ and is chosen before drawing the set. In particular, it can be the indicator of a set of integer words. The bound applies to each test separately.

**Quantitative estimate.** For each $\varepsilon>0$ there is a constant $z_0$ such that for all sufficiently large $n$, every $z_0\le z\le\sqrt{\log K}/5$, all $1\le r\le\min(\varepsilon,1)z/400$ and every such test, [GrowingInterval](../Probability/Windows/GrowingInterval.lean) proves

$$
 \Pr\{m<r\ \text{or}\ |A-b|>\varepsilon\}
 \le 3\exp\left(-\frac{9cK^2}{4z^2}\right).
$$

Taking $z=\sqrt{\log K}/5$, for any sequence $1\le r=o(z)$ the exceptional fraction tends to zero, including for a varying sequence of tests. The theorem `growing_probability` quantifies over both sequences. The identity `empiricalRaw_eq` spells out the sliding sum.

**Proof.** The comparison with the total count must be uniform as the price parameter decreases. For $0<\delta\le1$ and $\delta\log K\ge40$, we have $\delta\sqrt K\ge20$ by $\log\sqrt K\le\sqrt K-1$. Thus $\delta^2K\ge3$ and $\delta(\log K+1)\ge1$. [Precision](../Counting/LowerBounds/Precision.lean) absorbs the lower counting error and the upper envelope remainder into $c\delta K^2$ each, since the power savings dominate two logarithms. Together with the main upper error $2c\delta K^2$, the loss is at most $4c\delta K^2$. Thus [ReadyRate](../Counting/Interval/ReadyRate.lean) bounds the relative size of any family earning $t\sum D-m(8t^2+2\delta)\ge5c\delta K^2$ by $\exp(-c\delta K^2)$, uniformly for the bounded strategies above.

Let $p=s+r$, $e=2((3/4)^{\lfloor(s+1)/2\rfloor}+6r/(K+1))$, $0<t\le1/4$ and $\delta=t^2/4$. Suppose $m\ge cK^2/4$ and $r\le cK^2/8$. Write $Q=m-r+1$, so $Q\ge m/2$ and $m-Q\le p$. The telescoping bound gives

$$
 p\sum D\ge QA-m(b+e)-2p.
$$

If $A-b>2e+32tp+24p/(cK^2)$, then $2eQ\ge me$, $32tpQ\ge16tpm$ and $24pQ/(cK^2)\ge3p$. As $|b|\le1$, these inequalities imply $\sum D\ge16tm$. This earns at least $5c\delta K^2$. [AdaptiveGain](../Counting/LowerBounds/AdaptiveGain.lean) and [AdaptiveTail](../Counting/LowerBounds/AdaptiveTail.lean) apply the argument to both signs. The event $m<cK^2/4$ has probability at most $\exp(-cK^2\log K/8)$ by the gap-count estimate.

Finally take $t=3/z$, so $\delta\log K\ge225/4$. Choose $s$ fixed with $4(3/4)^{\lfloor(s+1)/2\rfloor}\le\varepsilon/4$. Set $z_0=\max(12,400s/\varepsilon)$. Then $s+r\le\varepsilon z/200$, $z\ge12$, $z^2\le K$ and $cK\ge8$. [AdaptiveScale](../Counting/LowerBounds/AdaptiveScale.lean) bounds the deviation threshold by $\varepsilon$. Summing the three exceptional fractions gives the claimed estimate. $\square$

## Two sampling results

Choose a ruler uniformly, then choose a starting position uniformly among complete windows on that ruler. If no window fits, return the zero vector. This gives every ruler equal weight regardless of its number of starts. Let $P_n$ be the resulting law on integer windows and $Q_n$ the rounded law above.

**Marginal law.** For $1\le r=o(\sqrt{\log K})$ we have $d_{\rm TV}(P_n,Q_n)\to0$. In [IntervalMarginal](../Probability/Windows/IntervalMarginal.lean), windowTest takes the inner average and sampleMean takes the outer average. For any test bounded in absolute value by one, the absolute difference of expectations is at most $\varepsilon/2$ plus twice the exceptional fraction at tolerance $\varepsilon/2$. Indeed both the inner average and the target expectation have absolute value at most one. At each size where a test has error at least $\varepsilon$, choose such a test, and choose zero elsewhere. The exceptional fraction for this sequence tends to zero by the preceding theorem. Eventually the error is strictly below $\varepsilon$, ruling out any such test. Applying this to indicators gives marginal_tv, with the size threshold uniform over all events.

**Empirical law after classification.** Fix $\varepsilon>0$ and use the quantitative range for $r$ above. Set $B=cK^2/z^2$. Before drawing the ruler, fix any map from windows to a finite set of $M\le B$ labels. Outside a fraction at most $3e^{-B}$, the ruler has a complete window and the empirical distribution of labels is within TV distance $\varepsilon$ of the image of $Q_n$. The map may depend on $n$. The parameter $z$ can be chosen as small as $\max(z_0,400r/\min(\varepsilon,1))$ whenever this is within the stated range, increasing the allowed number of labels for shorter windows. The exceptional set may depend on the map.

For each subset of labels, apply the quantitative estimate to the indicator of its inverse image. A short ruler is counted even for the empty subset. The union bound over the $2^M$ subsets gives at most $3\cdot 2^M e^{-9B/4}\le 3e^{-B}$. On the complement every subset satisfies the required bound, even if chosen after observing the ruler. See [IntervalCoarse](../Probability/Windows/IntervalCoarse.lean), theorems flexible_tv and simultaneous_tv.

## Full empirical TV at length one

**Theorem.** For each $\varepsilon>0$ there exists $a>0$ such that for all sufficiently large $n$, outside a fraction at most $3e^{-aK^2}$, the ruler has at least one gap and the empirical one-gap law differs from the rounded target by at most $\varepsilon$ in TV. This controls all subsets of the nonnegative integers simultaneously.

**Proof.** Choose $z=\max(z_0,400/\min(\varepsilon,1))$ independent of $n$. The map $x\mapsto\min(x,K+2)$ has $K+3$ possible labels, eventually fewer than $cK^2/z^2$. Every target gap belongs to $[1,K+1]$ and has a singleton fiber. For any event, the union of fibers contained in the event and the union of fibers meeting the event bound it from below and above. Both have the same target probability as the event. The simultaneous label estimate therefore applies with $a=c/z^2$. See [FullEvent](../Probability/Windows/FullEvent.lean), lemmas full_subset and one_gap_tv.

## Separation at length three

**Theorem.** Suppose only that $c>0$ and the upper capacity bound of Theorem 1 holds. For every $\varepsilon>0$, for all sufficiently large $n$, **every** admissible ruler $A$ has a finite set $S_A$ of triples with empirical probability one and rounded probability below $\varepsilon$. Thus the TV distance between the empirical triple law and the rounded triple law tends uniformly to one. The zero-vector convention still applies. The event depends on the ruler. The marginal result above takes the average over rulers before maximizing over events.

**Proof.** Write $N=K+1$ and let $Z$ be the sum of degrees in the discrete reference graph. Write $d_y$ for the degree of $y$, $P$ for the transition matrix, and $D$ for the stationary discrete triple law. Reversibility gives $D(x,y,z)=(d_y/Z)P(y,x)P(y,z)$. Each row is uniform on its neighbors, so its squared entries sum to $1/d_y$. Consequently [TripleCollision](../Probability/Markov/TripleCollision.lean) gives the exact identity

$$
\sum_{x,y,z} D(x,y,z)^2
=\sum_y (d_y/Z)^2 (1/d_y)^2 = N/Z^2.
$$

By Cauchy–Schwarz and $N^2\le 2Z$, any set of at most $CN^2$ triples has discrete mass at most $\sqrt{4C/N}$. Passing from zero-based bins to positive integer gaps is injective. The [rounded comparison](../Probability/Markov/RoundedTV.lean) costs at most $36/N$ in the bounded-test inequality at length three.

Take $S_A$ to contain zero and the triples indexed by the sliding sum. For fewer than three gaps we allow one padded triple in addition to zero. Its cardinality is at most the gap count plus two. By [the deterministic gap bound](../Counting/LowerBounds/GapCeiling.lean) this is at most $(c/2+3)N^2$ eventually, uniformly in $A$. The empirical probability is exactly one. The target mass is at most $\sqrt{4(c/2+3)/N}+36/N$, which tends to zero. See [TripleSupport](../Probability/Windows/TripleSupport.lean), theorem triple_separation. $\square$
