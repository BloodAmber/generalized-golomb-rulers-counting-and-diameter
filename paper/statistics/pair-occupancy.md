# A Poisson law for adjacent gap counts in interval rulers

AI-generated research draft, not peer reviewed. [Lean theorem](../../lean/Probability/Pairs/PairPoisson.lean) · [Indexing of actual gaps](../../lean/Probability/Pairs/PairIndex.lean) · [Interval model](../counting/interval-rulers.md)

Choose a subset of $\{0,\ldots,n-1\}$ uniformly among those with at most $f(d)$ representations of each positive difference $d$. Assume $f(d)=cd+O(d^{1-\alpha})$ for fixed $c,\alpha>0$ and integer nonnegative capacities. Set

$$
 K=\lfloor(3n/c)^{1/3}\rfloor,\qquad
 E_K=\{(i,j)\in\{1,\ldots,K+1\}^2:i+j\ge K\},\qquad Z=|E_K|.
$$

For a ruler $A$ with successive gaps $g_0,\ldots,g_{m-1}$, let $N_{ij}$ count positions $0\le t<m-1$ with $(g_t,g_{t+1})=(i,j)$. All counts are zero for fewer than two gaps. The empirical distribution of **counts over ordered pairs** is

$$
 H_A(k)=Z^{-1}\#\{(i,j)\in E_K:N_{ij}=k\},\qquad k\ge0.
$$

Each pair type gets equal weight, including types absent from the ruler. Sampling a position would instead weight a type by its number of occurrences.

**Theorem.** For every $\varepsilon>0$ there are $a>0$ and $C\ge0$ such that for all sufficiently large $n$,

$$
 \Pr\left\{\frac12\sum_{k\ge0}
 \left|H_A(k)-e^{-c}\frac{c^k}{k!}\right|\ge\varepsilon\right\}
 \le C e^{-aK^2}.
$$

In particular, the limiting mass at zero is $e^{-c}$. The result concerns a histogram on one random ruler. It makes no independence assertion for specified pairs or overlapping positions.

## A prediction for each row

Write $D_i=\{j:(i,j)\in E_K\}$, $d_i=|D_i|=\min(i+2,K+1)$. The reference transition averages uniformly over $D_i$. Fix any $u:\mathbb N\to[0,1]$. Define

$$
 P_d(0,k)=u(k),\qquad
 P_d(b+1,k)=P_d(b,k)+\frac{P_d(b,k+1)-P_d(b,k)}d.
$$

These predictions lie in $[0,1]$ by convexity. For a prefix of the gap list let $v_i$ count completed departures from $i$ to **any** next gap, including those outside $D_i$. Let $N_{ij}$ temporarily denote prefix counts. Every departure uses a gap of size $i$, so $v_i\le f(i)$ on every admissible prefix. The potential is

$$
 V=\sum_i\sum_{j\in D_i} P_{d_i}(f(i)-v_i,N_{ij}).
$$

The initial value is $B=\sum_i d_i P_{d_i}(f(i),0)$. If the last gap is $i\in[1,K+1]$ and another gap is read, put $b=f(i)-v_i-1$ before updating. Define the history-dependent test

$$
 F(x)=\begin{cases}
 P_{d_i}(b,N_{ix}+1)-P_{d_i}(b,N_{ix}) & x\in D_i,\\
 0 & x\notin D_i .
 \end{cases}
$$

Use zero on the empty history or if the last gap lies outside the row range. The change in $V$ is exactly $F(x)-PF$, where $P$ takes the reference average given the previous gap. Indeed the reduction of the remaining budget contributes the negative row average, and only a hit contributes $F(x)$. [PairForecast](../../lean/Probability/Pairs/PairForecast.lean) checks this identity including outside successors. [PairHistory](../../lean/Probability/Pairs/PairHistory.lean) telescopes it over the reversed history representation. [PairIndex](../../lean/Probability/Pairs/PairIndex.lean) proves the resulting counts agree with the forward consecutive pairs of the sorted point set.

Write $I(F)$ for the sum of these centered increments. Each additional prediction step changes a summand by at most $1/d_i$. Thus [PairApprox](../../lean/Probability/Pairs/PairApprox.lean) gives

$$
 \left|\sum_{(i,j)\in E_K} u(N_{ij})-B\right|
 \le |I(F)|+\sum_i(f(i)-v_i).
$$

## Exponential control of the remaining budget

Let $G(x)$ indicate a gap outside $[1,K+1]$. Its reference mean is zero. The sum of the $v_i$ counts the in-range gaps except possibly the final gap. Hence [PairOutside](../../lean/Probability/Pairs/PairOutside.lean) bounds the unused budget by $\sum_i f(i)-m+1+I(G)$. By the capacity envelope, for every fixed $\eta>0$ we eventually have $\sum_i f(i)+1\le(c/2+\eta)K^2$ ([PairBudget](../../lean/Probability/Pairs/PairBudget.lean)).

Fix $\varepsilon>0$. Apply the [gap-count bound](../../lean/Counting/Interval/GapLimit.lean) at relative tolerance $\min(1/2,\varepsilon/(2c))$. Outside this exceptional set $cK^2/4\le m\le cK^2$ and $m\ge(c/2-\varepsilon/4)K^2$. Use $\eta=\varepsilon/4$. An error above $\varepsilon K^2$ therefore requires at least one of $I(G),I(F),I(-F)$ to reach $\varepsilon K^2/4$.

For a test bounded in absolute value by one, a sum at least $\rho K^2$ on this size range earns the [family counting bound](../../lean/Counting/LowerBounds/FamilyRate.lean) with $t=\min(1/4,\rho/(16c))$ and $\delta=t^2/4$. In fact $16tm\le\rho K^2$ and
$tI-m(8t^2+2\delta)\ge5c\delta K^2$.
[PairTail](../../lean/Probability/Pairs/PairTail.lean) checks the inclusion and [PairOccupancy](../../lean/Probability/Pairs/PairOccupancy.lean) proves that the exceptional fraction is at most $4e^{-aK^2}$ for some $a>0$, uniformly for each preselected $u$. This step uses the original admissible ruler counts throughout.

## From generating functions to total variation

For $0\le s\le1$ take $u(k)=s^k$, with $0^0=1$. Then $P_d(b,k)=s^k(1-(1-s)/d)^b$. [PairPGF](../../lean/Probability/Pairs/PairPGF.lean) proves

$$
 \left|d(1-(1-s)/d)^b-d e^{-c(1-s)}\right|\le c+2|b-cd|.
$$

Indeed for $0\le x\le1$, $|1-x-e^{-x}|\le x^2$, so the error in the $b$th power is at most $bx^2$. Exponentiation on the negative half-line is 1-Lipschitz. Taking $x=(1-s)/d$ bounds the two contributions by $b/d$ and $|b-cd|$, respectively.

Since $i\le d_i\le i+2$, for any $\eta>0$ we have $|f(i)-cd_i|\le\eta i+O_\eta(1)$. Also $2Z\ge(K+1)^2$. [PairLimit](../../lean/Probability/Pairs/PairLimit.lean) proves $B/Z\to e^{-c(1-s)}$ uniformly in $s$. Thus for each fixed $s$, $\sum_j H_A(j)s^j$ converges to the Poisson generating function outside exponentially small exceptional fractions at any fixed tolerance. [PairLaw](../../lean/Probability/Pairs/PairLaw.lean) verifies both probability sums and generating functions. [PairTypical](../../lean/Probability/Pairs/PairTypical.lean) packages these estimates in a filter closed under finite intersections by the union bound.

For any probability mass $p$, truncating its generating function after degree $k$ costs at most $s^{k+1}$. Induct on $k$, subtracting the lower coefficients and dividing by $s^k$ for a fixed $s=\min(\varepsilon/4,1)>0$. The two remainders cost at most $2s$, and the difference after subtraction and before division is eventually below $\varepsilon s^k/4$ in the same filter. Thus each coefficient converges. Finally, for any two probability masses and finite $L$,

$$
 d_{\mathrm{TV}}(p,q)\le 1-\sum_{k<L}\min(p(k),q(k)).
$$

Choose $L$ so that the Poisson partial mass exceeds $1-\varepsilon$, then use convergence of those finitely many coefficients. [PairSeries](../../lean/Probability/Pairs/PairSeries.lean) and [PairPoisson](../../lean/Probability/Pairs/PairPoisson.lean) prove these steps, preserving exponentially small exceptional fractions. $\square$
