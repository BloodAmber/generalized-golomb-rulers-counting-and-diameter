# Counting all linear-multiplicity rulers in an interval

[IntervalCount](IntervalCount.lean) proves `RulerInterval.interval_count`, the linear-multiplicity case of Theorem 1. For $f(i)=i-1$ at positive distances, put $K=\lfloor(3n)^{1/3}\rfloor$. Then

$$
\log C_f(n)=\frac{K^2}{2}\left(\log K-\frac12\right)+o(K^2).
$$

[IntervalSets](IntervalSets.lean) counts subsets of $\{0,\ldots,n-1\}$ subject to every distance bound. Each distinct subset counts once, including the empty set, singletons and all distinct translates and reflections. This is the convention in [OEIS A400045](https://oeis.org/A400045).

## Upper bound by charging contiguous sums

[IntervalLM](IntervalLM.lean) proves the upper half for any $c>0$ with $f(i)\le ci+A i^{1-\alpha}$ eventually, where $A\ge0$ and $\alpha>0$. Use $K=\lfloor(3n/c)^{1/3}\rfloor$ and multiply the main term above by $c$.

Fix $0<\delta\le1$. For sufficiently large $K$, let

$$
H(x)=\max(\delta K,\min(x,K)),\qquad \beta=\log(\delta K)/K.
$$

Set $w(x)=\log H(x)+\delta-\beta x$ for $1\le x\le K$ and zero elsewhere. Prices are nonnegative since $H(x)\ge\delta K$. [IntervalRows](IntervalRows.lean) proves for each $y\ge0$

$$
\sum_{x=1}^n H(x)e^{-\beta x-w(x)-w(x+y)}\le H(y).
$$

For $x+y\le K$ the summand is at most $e^{-\beta(K-x-y)}$, giving at most $2/\beta$ by a geometric sum. For $x\le K<x+y$ there are at most $\min(y,K)$ terms of size at most $e^{-\delta}$. For $x>K$ the tail costs at most $K e^{-\beta K}/\beta$. The two outer bounds together fit inside $H(y)(1-e^{-\delta})$ once $\delta^3\log(\delta K)\ge6$.

Give a gap word of sum $s$ and first letter $y$ weight $H(y)\exp(-\beta s-\sum_I w(s_I))$, where $I$ ranges over nonempty contiguous blocks and $s_I$ is their sum. Use $y=K$ for the empty word. Prepending $x$ adds charges for $x$ and $x+y$ whenever the latter block exists. For an empty parent the second price vanishes. All further charges are nonnegative. Thus total weight at each length is at most $K$ by the row bound. On admissible words each distance $i$ contributes at most $f(i)w(i)$. Accounting for starts, lengths and the empty set, [IntervalUpper](IntervalUpper.lean) yields

$$
C_f(n)\le 1+n(n+1)K\exp\left(\beta n+\sum_{i=1}^K f(i)w(i)\right).
$$

[WeightedLog](WeightedLog.lean) bounds $\sum i\log i$ by $K(K+1)\log K/2-K(K-1)/4$. For $f(i)\le ci+E$ on this range, $3\le K$, $n\le K^4$ and $n\le c(K+1)^3/3$, [IntervalEstimate](IntervalEstimate.lean) bounds the excess in the logarithm above the main term by

$$
2c\delta K^2+(4c+10+E)K(\log K+1).
$$

[IntervalAsymptotic](IntervalAsymptotic.lean) absorbs finitely many exceptional capacities into the envelope, so $E=O(1+K^{1-\alpha})$. Choose $\delta$ first and then take $K$ sufficiently large.

## Lower bound for linear-multiplicity rulers

Each minimum-diameter reflection class at the full layer of $m=K(K-1)/2$ gaps contributes a distinct normalized subset. Its diameter $(K^3-K)/3$ is strictly below $n$ for positive $K$. [IntervalEmbed](IntervalEmbed.lean) proves the comparison. The [Part II count](attainment.md) has error at most $120m^{37/40}$, and the scale conversion costs at most another $(K/2)\log K$ in the lower estimate. Both are $o(K^2)$.

Run `python lean/rebuild.py PATH_TO_MATHLIB IntervalCount` with the [pinned environment](README.md). The separate [truncated-chain proof](linear-lower.md) gives the general lower bound and the gap count in Theorem 2.
