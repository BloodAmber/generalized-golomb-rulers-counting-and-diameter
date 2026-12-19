# Relative enumeration by truncating the distance constraints

[Exact recurrence](exact-transfer.md) · [Lean formulas](../../lean/Counting/Relative/Transfer.lean) · [State bound](../../lean/Counting/Relative/StateBudget.lean)

A linear-multiplicity ruler has fewer than $d$ pairs at each positive integer distance $d$. How far must a counting algorithm look to recover almost all of the constraints' effect? For both counts (fixing the number of marks in the second) in [Problem 5](https://arxiv.org/abs/2605.14229v2), a distance horizon of order $K^2/\log K$ suffices. Here $K$ is of the order of the square root of the typical number of marks. The approximants below are finite recurrences.

## Two asymptotic equivalents

Write $T_H(m,S)$ for the [transfer](exact-transfer.md#one-transfer-for-both-counts) with the distance horizon replaced by $H$ throughout the state and transition. Start with one mark, $m$ gaps and span $S$ left. Thus $T_H$ counts oriented sets with minimum zero, maximum $S$ and $m+1$ marks, imposing only the constraints through $H$. Indeed, prepending a gap $x$ adds exactly the tracked pairs with distances in $(x+F)\cap[1,H]$. No discarded offset can reenter. Reversal preserves the distance counts, so generating gaps in reverse order gives the stated count.

**Interval.** Let $C(n)$ count all rulers in $[0,n)$ and put $K=\lfloor(3n)^{1/3}\rfloor$. For large $K$ set

$$
 H=\left\lceil 2K^2/\log K\right\rceil,\qquad
 C_H(n)=1+\sum_{m,S=0}^{n-1}(n-S)T_H(m,S).
$$

The empty set contributes one. Each nonempty set has a unique starting point among $n-S$ choices. For all sufficiently large $n$,

$$
 1\le C_H(n)/C(n)\le 1+\exp(-K^2/4).
$$

**Minimum diameter.** Write $m=K(K+1)/2+t$ with $0\le t\le K$. Use the same function $H$ of this new $K$. Let $E(m+1)$ count minimum-diameter rulers up to translation and reflection. For all sufficiently large $K$, uniformly in $t$,

$$
 S=K(K+1)(K+2)/3+t(K+2),\qquad
 1\le \frac{T_H(m,S)}{2E(m+1)}\le 1+\exp(-K^2/4).
$$

The factor two comes from the true family. The [attainment and reflection results](optimal.md) give this span and two orientations per class for large $K$. We need no symmetry assumption on the truncated family.

## Counting violations without independence

For $A\subseteq[0,N)$ and fixed $d>0$, let $r_d$ count pairs at distance $d$, and put

$$
 q=\#\{x\in A:x+d<N\},\qquad
 w_N(A)=\exp((r_d-|A|)\log K-q).
$$

Extend the interval by one site. If no $x\in A$ satisfies $x+d=N$, the two choices at $N$ multiply the old weight by $1$ and $1/K$. Otherwise $q$ increases by one for both choices. Occupying $N$ also increases $r_d$ and $|A|$ by one each, so both multipliers equal $1/e$. In either case the sum is at most $\exp(1/K)$. Induction from the empty interval gives

$$
 \sum_{A\subseteq[0,N)} w_N(A)\le \exp(N/K).
$$

For $|A|\le M$ and $r_d\ge d>H$, each such weight is at least $\exp((H-M)\log K-M)$ when $K>1$. Taking a union over at most $N$ distances bounds the number of sets with any such violation by

$$
 N\exp\big(N/K+M+(M-H)\log K\big).
$$

This [weighted count](../../lean/Counting/Relative/DistanceWeight.lean) includes overlapping pairs, even chains of arbitrary length.

## Comparison with the true families

Take $M=K^2/2+4K$. In the interval case $N=n$ and $H\ge K$ eventually. For a nonempty truncated set with $b$ gaps, the sum of their lengths is at least

$$
 Kb-\sum_{i=1}^K i(K-i),
$$

since at most $i-1$ gaps can equal $i$. Using $n\le(K+1)^3/3$ gives $b\le K^2/2+3K$ and hence the required size bound. In the second case $N=S+1$ and $m+1\le M$ directly.

In both cases $N\le K^3/2$ eventually. The logarithm of the violation bound is at most

$$
 3\log K+K^2/2+M+M\log K-2K^2
 \le L-K^2/4,\qquad L=(K^2/2)(\log K-1),
$$

where the last inequality uses $(4K+3)\log K+4K\le K^2/4$ for large $K$. The [interval lower bound](interval-rulers.md) gives $\log C(n)\ge L$ eventually. For the oriented minimum family [Theorem 3](optimal.md) gives

$$
 \log(2E(m+1))\ge (m/2)(\log(2m)-1)-120m^{37/40}\ge L
$$

eventually, using $2m\ge K^2$ and $120m^{37/40}\le m/2$. These bounds hold uniformly across the layer. Every excess set is counted by the violation bound. Dividing by the corresponding true count proves both claims. See the [interval rate](../../lean/Counting/Relative/IntervalRelative.lean) and [uniform optimal rate](../../lean/Counting/Relative/OptimalRelative.lean).

## Size of the computation

Cache only states passing the capacity test. The frontier is a subset of $[0,H]$, and each of the $H+1$ counters including the dummy zero coordinate takes values in $[0,H]$. The [formal bound](../../lean/Counting/Relative/StateBudget.lean) on these states is

$$
 2^{H+1}(H+1)^{H+1}\le \exp(9K^2).
$$

Indeed $(H+1)\log K\le 3K^2$ and $H+1\le K^2$ eventually. The remaining gap count and span add at most $(N+1)^2$ choices. Each entry tries at most $N$ gaps. A table indexed by the bit mask and base-$(H+1)$ counter vector therefore uses $\exp(O(K^2))$ arithmetic operations. Entries count compositions of span at most $N$, so $O(N+1)$ bits suffice per entry. This implementation analysis follows from the state bound. Lean checks the recurrence, its interpretation, the error and the state bound. It does not verify a specific cache implementation or machine runtime.

The true counts grow as $\exp(\Theta(K^2\log K))$. The saving over listing every ruler is asymptotic. The proof gives very conservative thresholds, and a simple closed asymptotic expression independent of this growing recurrence remains unknown here.
