# The greedy asymptotic persists below linear growth

Separate research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed. This note addresses a narrow interval in the sublinear regime raised in [van Doorn and Gupta, Section 8](https://arxiv.org/abs/2612.08564). The Lean proof ends with [Sublinear.diameter_asymptotic](../../lean/Diameter/SublinearBounds/SublinearAsymptotic.lean).

**Theorem.** Let $f(d)\sim c d^p$, where $c>0$, $1-10^{-9}\le p<1$, and the capacities are nonnegative integers. The minimum diameter $D_f(n)$ of an $n$-mark integer ruler with every positive difference $d$ represented at most $f(d)$ times satisfies

$$
 D_f(n)\sim\frac{c}{p+2}\left(\frac{(p+1)n}{c}\right)^{(p+2)/(p+1)}.
$$

The exponent interval is deliberately conservative. Write $\delta=1-p$, $\lambda=10^{-5}$. The idea is to preserve the target gap frequencies while removing mass from a strip just above the adjacency threshold. Two successive exposures control the unbounded part of the kernel at tiny gaps.

## 1. Joint density

Work directly on the integer grid $1\le i,j\le K$. Write $D_i=(K/i)^\delta$, $w_i=iD_i=K(i/K)^p$, and $g_i=D_i-1$ for $2i\le K$, zero otherwise. The following estimate will also be used with larger exponents. For $0\le h<1$ and $1\le n\le K$,

$$
 (1-h)\sum_{i=1}^n(K/i)^h\le K^h n^{1-h}.
$$

Indeed, concavity gives $(1-h)i^{-h}\le i^{1-h}-(i-1)^{1-h}$. Sum and multiply by $K^h$. In particular $\sum_i g_i\le 2\delta K$. Also $i\le w_i\le i+\delta(K-i)$ by concavity. See [SublinearPowers](../../lean/Diameter/Sublinear/SublinearPowers.lean) and [SublinearKernel](../../lean/Diameter/Sublinear/SublinearKernel.lean).

Start with $A_{ij}=\mathbf1_{i+j>K}(1+g_i+g_j)$. Every lower-half row already sums to $w_i$. On $S=\{i:2i>K\}$ put $q=|S|$, $r_i=w_i-\sum_j A_{ij}$. Add to $A$ on $S\times S$ the symmetric correction

$$
 (r_i+r_j)/q-\sum_{k\in S} r_k/q^2.
$$

Its row sums on $S$ are $r_i$. Both $w_i-i$ and $\sum_j A_{ij}-i$ lie in $[0,2\delta K]$, so $|r_i|\le2\delta K\le4\delta q$. The correction is at most $12\delta$ in absolute value.

Let $E$ be the strip $0.30K<i<0.40K$, $K<i+j\le1.04K$. For $a=\lfloor K/5\rfloor$ subtract $\lambda$ on $E$ and its translate by $(a,a)$, add $\lambda$ on its translates by $(a,0)$ and $(0,a)$, then add the transpose of this entire change. All pieces lie inside the triangle and in the grid. Each row and column change sums to zero. [SublinearStrip](../../lean/Diameter/Sublinear/SublinearStrip.lean) checks the translations including their integer endpoints. By [SublinearDensity](../../lean/Diameter/Sublinear/SublinearDensity.lean) the final symmetric matrix $J$ has exact row sums $w_i$, vanishes for $i+j\le K$ and satisfies on the triangle

$$
 1-\beta\le J_{ij}\le 1+\beta+g_i+g_j,\qquad
 \beta=8\lambda+12\delta<0.000081.
$$

For $K<i+j\le1.04K$ no positive translated piece contributes. In the upper bound replace $\beta$ by $12\delta-\lambda\mathbf1_{0.30K<i<0.40K}$.

## 2. Sampling

Fix $0<\tau\le10^{-6}$ and let $K\to\infty$. Set $L=\lfloor\tau K\rfloor$ and retain $L<i\le K$. Write $H_i=\sum_{j>L}J_{ij}$ and $Z=\sum_{i>L}H_i$. Then

$$
 (1-10^{-5})i\le H_i\le w_i.
$$

Only rows $i>K-L$ lose any mass. There $g_i=0$, and the loss is at most $2L+\sum_j g_j\le 2L+2\delta K<10^{-5}i$. See [SublinearTruncation](../../lean/Diameter/Sublinear/SublinearTruncation.lean).

Use the stationary Markov chain with probabilities $\pi_i=H_i/Z$ and transitions $P_{ij}=J_{ij}/H_i$. Take any $3\le m\le(1-\epsilon)cK^{p-1} Z$ gaps with $0<\epsilon<1$, and put $\eta=\epsilon/4$. [SublinearChain](../../lean/Diameter/Sublinear/SublinearChain.lean) proves $\pi_i P_{ij}=J_{ij}/Z=\pi_j P_{ji}$ and verifies the transition support.

Write $S=\{i:2i>K\}$ and let $\nu$ be uniform on $S$. Each allowed transition has probability at least $4/(5K)$ by the bounds on $J$ and $H_i\le i+2\delta K$. A lower-half letter must move to $S$, and an upper-half letter moves there with probability at least $2/5$. Since all transitions within $S$ are allowed and $|S|\ge K/2$, [SublinearMix](../../lean/Diameter/Sublinear/SublinearMix.lean) gives $P^2(i,\cdot)\ge(4/25)\nu$. From any start, after skipping $g$ steps the total variation distance of the next $r$ letters from the stationary window law is at most $(21/25)^{\lfloor(g+1)/2\rfloor}$. This is at most $K^{-3}$ for $g=\lceil40\log K\rceil$.

### A finite window bound

Let $E$ be any Boolean test on $r\ge1$ letters with stationary mass $q$. Let $X$ count its hits at the first $n$ starts, with $n+r\le m+1$, and put $b=r+g$. For $t>0$, [SublinearAllWindows](../../lean/Diameter/SublinearBounds/SublinearAllWindows.lean) proves

$$
 \Pr\{X\ge g+1+n(1+\eta)(q+2K^{-3})+t\}
 \le b\exp\left(-\frac{\log(1+\eta)t}{b}\right).
$$

Charge the first $g+1$ starts deterministically. Split the others by their zero-based start modulo $b$. In one class of size $N$, the conditional exponential moment of the next indicator at $\theta=\log(1+\eta)$ is at most $\exp(\eta(q+2K^{-3}))$, by the window bound from any restart. [SublinearSparse](../../lean/Diameter/Sublinear/SublinearSparse.lean) factors the path weight at the prefix ending $g$ steps before the last window. Summing over continuations and iterating bounds the moment of the class count by $\exp(N\eta(q+2K^{-3}))$. Empty classes cause no problem. Since $\eta\le(1+\eta)\theta$, a violation requires a class with count at least $N(1+\eta)(q+2K^{-3})+t/b$. Apply the exponential bound and sum over the classes. This step uses no independence across classes.

For $0\le F\le1$, replace $q$ by its stationary mean and $X$ by the sum of $F$ over the same windows. [SublinearBounded](../../lean/Diameter/Sublinear/SublinearBounded.lean) proves the same upper tail after adding $n/N$ to the threshold and multiplying the probability bound by $N$, for each positive integer $N$. Indeed, the $N$ tests $k<\lfloor NF\rfloor$, $0\le k<N$, sum to $\lfloor NF\rfloor$. Their combined mean is at most $N\mathbb EF$, and rounding loses at most one per start before division by $N$. A violation forces a violation for one of the tests. Applying this also to $1-F$ and rescaling gives $o(m)$ fluctuations in probability for any uniformly bounded fixed-window statistic with $n\le m$ and $m$ of order $K^{p+1}$. For fixed $\tau$ the uniform bound may depend on $\tau$. For a prescribed accuracy take $N$ large, $\eta$ small and $t$ a sufficiently small fixed multiple of $m$.

### Distances through $K$

Only single gaps contribute by [SublinearGaps](../../lean/Diameter/Sublinear/SublinearGaps.lean). For every retained $i$, $m(1+\eta)H_i/Z\le(1-3\eta)c i^p$, while $f(i)\ge(1-\eta)c i^p$ eventually, uniformly since $i\ge\tau K$. The mixing correction $2m(1+\eta)/K^3$ is at most $8c$ since $Z\le2K^2$. Choose $t=\eta c\tau K^p$. Then $i^p\ge\tau K^p$ and $g+1+8c\le t$ eventually. Thus the window threshold is at most $f(i)$. The union over all letters costs at most $K^{-4}$ for large $K$ by [SublinearRate](../../lean/Diameter/SublinearBounds/SublinearRate.lean), since $(\log K)^2=o(K^p)$.

## 3. Two or three gaps

For $d=K+u$, $1\le u\le K$, set $v=u/K$. Multiply stationary hit probabilities by $Z$. Pairs contribute at most

$$
 (1+\beta)(K-u+1)+4\delta K.
$$

For $v\le0.04$ the stronger bound is $(1+12\delta)(K-u+1)+4\delta K-\lambda(0.1K-2)$ by the strip construction. [SublinearPairBounds](../../lean/Diameter/Sublinear/SublinearPairBounds.lean) sums over the full diagonal $u\le i\le K$ using nonnegativity for omitted endpoints.

Triples $(x,y,z)$, now integer letters, contribute $J_{xy}J_{yz}/H_y$ each. With $D_i=(K/i)^\delta$, each such weight is bounded above by

$$
 (1+0.00018)D_xD_y^2D_z/y
$$

because $1+g_i\le D_i$. For fixed $y$, a contributing triple has $K-y<x\le u-1$. Its first letter determines its last. Thus the number $N_y$ of triples is at most $\max(0,u-1+y-K)\le y(u-1)/K$, using $(K-y)(K-u+1)\ge0$. Summing $N_y/y$ gives at most $u-1$.

For the excess, $2D_x D_z\le D_x^2+D_z^2$. The maps $x\mapsto x+y-K$ and $z\mapsto z+y-K$ each inject the contributing triples into $[1,y]$ at fixed $y$. Their values are at most the corresponding original letters. By monotonicity and nonnegativity, [SublinearTriplePower](../../lean/Diameter/SublinearBounds/SublinearTriplePower.lean) and [SublinearExcess](../../lean/Diameter/SublinearBounds/SublinearExcess.lean) give

$$
 \sum_{x,z}(D_xD_y^2D_z-1)
 \le \sum_{i=1}^y(D_y^2D_i^2-1)
 \le y\left(\frac{(K/y)^{4\delta}}{1-2\delta}-1\right).
$$

Divide by $y$ and sum, using $((1-2\delta)(1-4\delta))^{-1}-1\le10\delta$. The triple contribution is at most $(1+0.00018)(u-1+10\delta K)$.

For $K\ge100$, the two bounds together give the explicit margin

$$
 Z(q_2+q_3)+K/2000000\le K(1+u/K)^p,
$$

where $q_r$ is the stationary mass of an $r$-letter sum equal to $K+u$. [SublinearMargin](../../lean/Diameter/SublinearBounds/SublinearMargin.lean) uses $(1+v)^p\ge1+0.9v$ and separates $25u\le K$ from $25u>K$. Four consecutive gaps exceed $2K$. [SublinearSegments](../../lean/Diameter/SublinearBounds/SublinearSegments.lean) identifies the distance count exactly with the sum of the two window counts at $m-1$ and $m-2$ starts, respectively.

For each count use the window bound with $t=\eta cK^p/2$. The two main terms together are at most $(1-3\eta)c(K+u)^p$. Each remaining charge is at most $g+1+8c+t\le2t$ eventually, so the sum of thresholds is at most $f(K+u)$. Taking the union over $u$ and both lengths costs at most $2/K^4$. Including the single gaps, [Sublinear.through_two](../../lean/Diameter/SublinearBounds/SublinearThroughTwo.lean) bounds the probability of any violation through $2K$ by $3/K^4$ for all sufficiently large $K$. This statement holds for every integer $m\ge2$ up to the chosen sample length.

## 4. Long distances

In this section enlarge $\beta$ to $81/10^6$, as in the Lean estimates. Fix $d>2K$. When the next gap at step $t$ is exposed, each earlier partial sum compatible with a hit specifies one candidate gap $k$. Let $N_t$ count candidates allowed by the current letter $i=X_{t-1}$. At most two are possible as in Part I. For $t\ge3$ the conditional hit probability is bounded by

$$
 B_t+F_t,\qquad
 B_t=N_t(1+\beta+g_i)/H_i,\quad
 F_t=\sum_{k\text{ candidate}} g_k/H_i .
$$

Earlier steps cannot hit. Write $S=[0.8K,0.96K]$ on the integer grid. If $2K<d\le2.1K$ and the last three gaps all lie in $S$, there is at most one candidate. A suffix of length one is too short, and three or more terms are too long. Thus replace $N_t$ in $B_t$ by two minus the indicator of this triple in that distance range for $t\ge4$, and by two otherwise.

We cannot bound $g_k$ uniformly as $\tau\downarrow0$. Instead condition on the history through $t-2$, ending with letter $z$. A contribution to $F_t$ needs $k\le K/2$ and hence $i>K/2$. Fix $k$ first. Since $d>2K$, deleting $k$ from a hit leaves a nonempty segment of sum $d-k$ ending at $i$. The two-candidate argument applied to the fixed history through $t-2$ and the target $d-k$ allows at most two distinct $i$. Summing first over these letters and then over $k$ uses only the transition probabilities given that history. Therefore

$$
 \mathbb E(F_t\mid X_1,\ldots,X_{t-2})
 \le 2\frac{1+\beta+g_z}{H_z}\frac{2\delta K}{0.49K}
 \le 9\delta\frac{1+\beta+g_z}{H_z}.
$$

Here $g_i=0$ and $H_i\ge0.49K$ on the contributing terms. Write $r_i=(1+\beta+g_i)/H_i$, and let $Y_t$ indicate a hit ending at $t$. For $t\ge4$ put $a=X_{t-3}$, $z=X_{t-2}$. Combining the preceding bounds gives

$$
 \mathbb E[Y_t\mid X_1,\ldots,X_{t-2}]\le R_d(a,z)
 =9\delta r_z+2\sum_i P_{zi}r_i
 -\mathbf1_{\{10d\le21K,\ a,z\in S\}}\sum_{i\in S}P_{zi}r_i .
$$

This is the two-step bound in [SublinearMean](../../lean/Diameter/Sublinear/SublinearMean.lean). For a stationary pair $(A,Z')$, stationarity and $Z\pi_i r_i=1+\beta+g_i$ bound the expectation of the first two terms, multiplied by $Z$, by
$(2+9\delta)(1+\beta+2\delta)K\le 2.00017K$.
For $K\ge100$ the strip contains at least $0.15K$ letters. From each such letter the probability of another strip letter is at least $0.15\cdot0.8=0.12$ by the active transition bound. When $10d\le21K$, reversing the two transitions by detailed balance gives the following lower bound on the subtracted expectation times $Z$.

$$
 \sum_{i\in S} Z\pi_i r_i\sum_{z\in S}P_{iz}\sum_{a\in S}P_{za}
 \ge 0.15K(0.12)^2=0.00216K .
$$

Thus $Z\mathbb E R_d(A,Z')$ is at most $1.9981K$ in the first range and $2.00017K$ in the second. See [SublinearBand](../../lean/Diameter/Sublinear/SublinearBand.lean) and `local_mean` in [SublinearMean](../../lean/Diameter/Sublinear/SublinearMean.lean).

Put $A=(L+1)/6$. Then $0\le A R_d\le1$. Indeed $r_i\le2/(L+1)$ since for $i\le K/2$ no mass is removed from the row and $H_i=i(1+g_i)$, while for larger $i$ we have $g_i=0$ and $H_i\ge0.99999i$. Use the two nonnegative slot counts (one or two) and $9\delta\le1$. [SublinearRateScale](../../lean/Diameter/SublinearBounds/SublinearRateScale.lean) verifies the range and the stationary mean of the scaled statistic.

For the $n=m-3$ consecutive windows in $Q=\sum_{t=4}^m R_d(X_{t-3},X_{t-2})$, use Section 2 with $N=K$, $g=\lceil40\log K\rceil$, $C=cK^p$, $t=2C$. Let $b_0$ be $1.9981$ or $2.00017$ and $b$ be $1.999$ or $2.001$, respectively. The threshold for $A Q$ is at most

$$
 g+1+n(1+\eta)(A b_0 K/Z+2K^{-3})+2C+n/K
 \le A b_0 C+5C\le A b C .
$$

Indeed $n(1+\eta)\le cK^{-\delta}Z$, $Z\le2K^2$, $n/K\le2C$ and the mixing correction is at most $8c$. Eventually $g+1+8c\le C$ and $A\ge10000$ for fixed $\tau>0$. See [SublinearLongCut](../../lean/Diameter/SublinearBounds/SublinearLongCut.lean).

To handle dependence, split $t\ge4$ by parity. For either parity $j$, write $Y^{(j)},Q^{(j)}$ for the corresponding sums. For any $u>0$, successive conditioning through $t-2$ gives
$\mathbb E\exp(uY^{(j)}-(e^u-1)Q^{(j)})\le1$
since $1+x\le e^x$. [SublinearCompensated](../../lean/Diameter/Sublinear/SublinearCompensated.lean) proves the conditional inequality for one pair of transitions using the actual suffix hit event. By convexity, the exponential of the average of the two exponents is at most the average of their exponentials. Its expectation is at most one, with no independence requirement. See [SublinearParity](../../lean/Diameter/Sublinear/SublinearParity.lean) for this last implication and the tail estimate. Thus the probability of excess at $d$ together with $Q\le bcK^p$ is at most

$$
 \exp\left(\tfrac12((e^u-1)bcK^p-u f(d))\right).
$$

Only step three can contribute an omitted hit. Excess requires at least $f(d)+1$ hits, leaving at least $f(d)$ in the two parity sums. [SublinearSnoc](../../lean/Diameter/Sublinear/SublinearSnoc.lean) factors the path weights and [SublinearPhase](../../lean/Diameter/Sublinear/SublinearPhase.lean) iterates the bound for both parities. [SublinearLink](../../lean/Diameter/Sublinear/SublinearLink.lean) identifies the window sum and bounds the actual segment count. [SublinearLongTail](../../lean/Diameter/SublinearBounds/SublinearLongTail.lean) proves the joint tail above for arbitrary nonnegative $u$ and real threshold $B$ in place of $bcK^p$.

For the numerical slack, take $x=2$ or $2.1$ respectively. We have $x^\delta\le 1+\delta(x-1)\le1.00001$ and $d\ge xK$, so $0.9999d^p\ge(b+0.0005)K^p$. Eventually $f(d)\ge0.9999cd^p$ simultaneously for $d>2K$. Taking $u=\log(10001/10000)\ge1/10001$, the exponent is at most $-C/10^8$ in both ranges by [SublinearLongSlack](../../lean/Diameter/SublinearBounds/SublinearLongSlack.lean).

[SublinearLongFinite](../../lean/Diameter/SublinearBounds/SublinearLongFinite.lean) adds the window tail to the joint bound. [SublinearLongUnion](../../lean/Diameter/SublinearBounds/SublinearLongUnion.lean) sums over distances through $mK$ and rules out all larger distances. Writing $h=2+g$, [SublinearLongSample](../../lean/Diameter/SublinearBounds/SublinearLongSample.lean) therefore bounds the probability of any excess above $2K$ by

$$
 mK\left(e^{-C/10^8}+Kh\exp(-2\log(1+\eta)C/h)\right).
$$

Each summand inside the parentheses is eventually at most $K^{-8}$. For the first, $8\log K\le C/10^8$ eventually. For the second, square the bound $Kh\exp(-\log(1+\eta)C/h)\le K^{-4}$ from [SublinearRate](../../lean/Diameter/SublinearBounds/SublinearRate.lean) and use $Kh\ge1$. As $m\le2cK^2$ and eventually $4c\le K$, the long-distance failure probability is at most $K^{-4}$. Together with the estimates through $2K$, [SublinearAllDistances](../../lean/Diameter/SublinearBounds/SublinearAllDistances.lean) gives probability at most $4K^{-4}$ that any positive distance exceeds its capacity.

## 5. Removing the truncation

For $q>0$ the tangent inequalities for $x^{q+1}$ at $i-1$ and $i$ bound its increment between $(q+1)(i-1)^q$ and $(q+1)i^q$. Summing gives [SublinearPowerSum](../../lean/Diameter/Sublinear/SublinearPowerSum.lean)

$$
 \frac{K^{q+1}}{q+1}\le\sum_{i=1}^K i^q\le\frac{K^{q+1}}{q+1}+K^q.
$$

Write $M=\sum_{i>L}iH_i$ and $B_\tau=1/(p+1)-2\tau$. On $L<i\le K-L$ the row is intact and $K^{-\delta}H_i=i^p$. Dropping the other $2L$ terms from the full power sum costs at most $2LK^p$. Also $K^{-\delta}H_i\le i^p$ for all retained rows. Applying the power sum bounds at $p$ and $p+1$ gives

$$
 K^{-\delta} Z\ge B_\tau K^{p+1},\qquad
 K^{-\delta} M\le \frac{K^{p+2}}{p+2}+K^{p+1}.
$$

See [SublinearMoments](../../lean/Diameter/Sublinear/SublinearMoments.lean). For all sufficiently large $K$ take any $3\le m\le(1-\epsilon)cB_\tau K^{p+1}$. Apply the bounded-window estimate to $X_i/K$ with $N=K$, $r=1$ and $t=C=cK^p$. The mean is $M/(ZK)$. Except with probability at most $K^{-4}$ the diameter is below

$$
 K\left[g+1+m(1+\eta)\left(\frac{M}{ZK}+2K^{-3}\right)+C+m/K\right]
 \le c\left(\frac{K^{p+2}}{p+2}+5K^{p+1}\right).
$$

Indeed $m(1+\eta)\le cK^{-\delta}Z$, $g+1+8c\le C$ eventually, the mixing term inside the brackets is at most $8c$, and $m/K\le2C$. The probability of either a capacity failure or a diameter failure is at most $5K^{-4}<1$. Hence a valid ruler satisfying this diameter bound exists. [SublinearSpan](../../lean/Diameter/Sublinear/SublinearSpan.lean) and [SublinearWitness](../../lean/Diameter/SublinearBounds/SublinearWitness.lean) prove the probabilistic step, [SublinearDiameterCut](../../lean/Diameter/SublinearBounds/SublinearDiameterCut.lean) bounds the threshold, and [SublinearConstruction](../../lean/Diameter/SublinearBounds/SublinearConstruction.lean) combines them with $L=\lfloor\tau K\rfloor$.

### Passing to the minimum over point sets

Translate the least mark to zero. The sorted marks form a strictly increasing list, and the consecutive gaps are positive integers. The list of all pairwise positive differences equals the list of all contiguous gap sums, including multiplicities. Conversely, prefix sums reconstruct the normalized marks and the sum of gaps is the diameter. [PointLists](../../lean/Foundations/PointLists.lean) and [PowerMarks](../../lean/Diameter/Superlinear/PowerMarks.lean) supply these identities for arbitrary capacities. In [SublinearMinimum](../../lean/Diameter/SublinearBounds/SublinearMinimum.lean), `minimumSpan f n` takes the infimum in the natural numbers over diameters of normalized sets with $n-1$ gaps. The theorem `attained` proves existence of a minimizing set with exactly $n$ marks for all sufficiently large $n$.

Put $q=p+1$ and $R=(qn/c)^{1/q}$. Fix $a>1$. By continuity choose $0<e\le10^{-6}$ so small that

$$
 (1-4e)(1/q-2e)a^q>1/q .
$$

Set $\eta=\tau=e$, $\epsilon=4e$, and $K=\lceil aR\rceil$. Then $m=n-1$ satisfies the sample size inequality. Since $K/R\to a$ and $K^q/R^{q+1}\to0$, the construction gives

$$
 \limsup_{n\to\infty}\frac{D_f(n)}{R^{q+1}}\le\frac{ca^{q+1}}{q+1}.
$$

Let $a$ decrease to one. See [SublinearGrid](../../lean/Diameter/Sublinear/SublinearGrid.lean), [SublinearLimits](../../lean/Diameter/Sublinear/SublinearLimits.lean) and [SublinearUpper](../../lean/Diameter/SublinearBounds/SublinearUpper.lean).

For the reverse inequality fix $b>c$ and choose $N$ so that $f(i)\le b i^p$ for $i>N$. Put $E=\sum_{i=1}^N f(i)$. For any ruler with $m=n-1$ gaps, start by charging $K$ per gap. Each gap of size $i\le K$ reduces this charge by $K-i$, and there are at most $f(i)$ such gaps. Thus for every integer $K\ge1$,

$$
\begin{aligned}
 D_f(n)&\ge K(n-1)-KE-b\sum_{i=1}^K(K-i)i^p\\
 &\ge K(n-1)-KE-b\left[K^{q+1}\left(\frac1q-\frac1{q+1}\right)+K^q\right].
\end{aligned}
$$

The second inequality uses the upper power sum bound for $p$ and the lower one for $p+1$. This is [SublinearPrice](../../lean/Diameter/Sublinear/SublinearPrice.lean). Taking $K=\lceil R\rceil$ and using $n=cR^q/q$ yields

$$
 \liminf_{n\to\infty}\frac{D_f(n)}{R^{q+1}}
 \ge \frac cq-b\left(\frac1q-\frac1{q+1}\right).
$$

Let $b$ decrease to $c$. Both bounds converge to $c/(q+1)$, proving the stated asymptotic. $\square$

[SublinearAsymptotic](../../lean/Diameter/SublinearBounds/SublinearAsymptotic.lean) proves convergence of the ratio to one. The Lean statement also includes $p=1$.
