# Empirical windows in a uniformly chosen interval ruler

[IntervalProbability](IntervalProbability.lean) gives the two probability limits in Theorem 2. [IntervalWindows](IntervalWindows.lean) gives the exponential bound in cardinality form. The proof works with the same assumptions as [Theorem 1](LinearCount.lean). The interval ensemble includes all distinct translates, both orientations when distinct, singletons and the empty set.

Let $K=\lfloor(3n/c)^{1/3}\rfloor$. For $m$ consecutive gaps $g_0,\ldots,g_{m-1}$, a fixed positive length $r$ and a bounded continuous function $u$ on $[0,\infty)^r$, use the statistic

$$
A_u(g)=\frac1{m-r+1}\sum_{i=0}^{m-r}u(g_i/K,\ldots,g_{i+r-1}/K).
$$

[WindowIdentity](WindowIdentity.lean) identifies the implementation with this sum for any positive gap list reconstructing the sorted set. Sets with $m<r$ are counted as exceptions. The limit $\mu_r$ is the law of a trajectory with initial density $2x$ on $(0,1]$ and update $x\mapsto1-x+xU$ with a fresh independent uniform seed. See [ChainSeed](ChainSeed.lean) for the construction and [StationaryChain](StationaryChain.lean) for invariance. In the final theorem the natural-number parameter is $r-1$.

For every $\varepsilon>0$ and each such $u$, some $a>0$ makes the fraction of exceptions at most $3\exp(-aK^2)$ for all sufficiently large $n$. The event for $m\ge r$ is $|A_u-\int u\,d\mu_r|>\varepsilon$. This is a test-by-test statement. It does not assert simultaneous accuracy for all tests on an individual set.

## Comparing a weighted row

Use the [distance prices](interval.md), and write $T_y(x)=H(x)\exp(-\beta x-w(x)-w(x+y))$. Map a positive letter to its value clipped at $K+1$. In Lean the reference states have zero-based indices. Let $P$ select uniformly among letters $z\in[1,K+1]$ with $y+z\ge K$, using the clipped previous letter. For $0\le F\le B$, [RowComparison](RowComparison.lean) proves

$$
\sum_{x=1}^n T_y(x) F(x) \le H(y)(PF(y)+\delta B).
$$

On $x\le K<x+y$, the number of reference successors is at most $H(y)+3$. Thus $e^{-\delta}$ times this degree is at most $H(y)$ when $\delta^2K\ge3$. The other two ranges cost at most $\delta H(y)$ in total. This comparison leaves the original admissible word space intact.

## From predictions to counts

Allow $F$ to depend on the full previously generated history and satisfy $|F|\le1$. The increment is $D=F-PF$. [RowBet](RowBet.lean) bounds the row with the factor $e^{tD}$ by $H(y)e^{8t^2+2\delta}$ for $0\le t\le1/4$, using $e^{v-2v^2}\le1+v$ for $v\ge-1/2$. [IntervalBet](IntervalBet.lean) iterates this estimate on a prefix tree. If $t\sum D-m(8t^2+2\delta)\ge b$ on every selected word, the count at length $m$ is at most

$$
K\exp\left(\beta n+\sum_{i\le K} f(i)w(i)-b\right).
$$

[IntervalFamily](IntervalFamily.lean) restores the starting point and sums over lengths. [FamilyRate](FamilyRate.lean) compares with the full count. No independence assumption on overlapping windows is needed.

## Recovering the continuous forecast

Normalize $|u|\le1$. Let $B$ evaluate the most recent complete window, returning zero before the first one. Let $P$ act on histories by appending one reference step. For $p=r+s$, define $V=\sum_{j=0}^{p-1}P^j B$. Then $V-PV=B-P^pB$ and $|V|\le p$. [ForecastSum](ForecastSum.lean) uses the test $V/p$ and telescopes along every actual history, with boundary error at most $2p$ before division.

[HorizonLaw](HorizonLaw.lean) compares $P^pB$ with the expectation under the rounded continuous law. The error is bounded by $2((3/4)^{\lfloor(s+1)/2\rfloor}+6r/(K+1))$. [IntervalForecast](IntervalForecast.lean) checks convergence of the rounded expectation by uniform continuity on a compact box. Large observed gaps are allowed and the row comparison uses boundedness on their whole range.

Choose $s$ first and then $K$ sufficiently large. An upper deviation forces $\sum D\ge m\varepsilon/(2p)$ once $m$ is large. [WindowUpper](WindowUpper.lean) takes $t=\min(1/4,\varepsilon/(32p))$ and $\delta=t^2/4$. [WindowDeviation](WindowDeviation.lean) applies the same estimate to the negative test and uses [GapLimit](GapLimit.lean) for $m<cK^2/4$. The three exceptional fractions give the displayed bound. The normalization by a general positive bound on $|u|$ is handled in [IntervalWindows](IntervalWindows.lean).

[NonnegativeTest](NonnegativeTest.lean) extends a test by clipping each coordinate below at zero. The extension agrees with the original on all observed gaps and almost surely under the comparison law. Thus the probability limit and tail estimate only require boundedness and continuity on the nonnegative orthant.

Run `python lean/rebuild.py PATH_TO_MATHLIB NonnegativeTest` with the [pinned toolchain](README.md).
