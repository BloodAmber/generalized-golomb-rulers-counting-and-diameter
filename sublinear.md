# The greedy asymptotic persists below linear growth

Separate research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed. This note addresses a narrow interval in the sublinear regime raised in [van Doorn and Gupta, Section 8](https://arxiv.org/abs/2612.08564). It is outside the six-theorem PDF and has no end-to-end Lean proof.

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

Indeed, concavity gives $(1-h)i^{-h}\le i^{1-h}-(i-1)^{1-h}$. Sum and multiply by $K^h$. In particular $\sum_i g_i\le 2\delta K$. Also $i\le w_i\le i+\delta(K-i)$ by concavity. See [SublinearPowers](lean/SublinearPowers.lean) and [SublinearKernel](lean/SublinearKernel.lean).

Start with $A_{ij}=\mathbf1_{i+j>K}(1+g_i+g_j)$. Every lower-half row already sums to $w_i$. On $S=\{i:2i>K\}$ put $q=|S|$, $r_i=w_i-\sum_j A_{ij}$. Add to $A$ on $S\times S$ the symmetric correction

$$
 (r_i+r_j)/q-\sum_{k\in S} r_k/q^2.
$$

Its row sums on $S$ are $r_i$. Both $w_i-i$ and $\sum_j A_{ij}-i$ lie in $[0,2\delta K]$, so $|r_i|\le2\delta K\le4\delta q$. The correction is at most $12\delta$ in absolute value.

Let $E$ be the strip $0.30K<i<0.40K$, $K<i+j\le1.04K$. For $a=\lfloor K/5\rfloor$ subtract $\lambda$ on $E$ and its translate by $(a,a)$, add $\lambda$ on its translates by $(a,0)$ and $(0,a)$, then add the transpose of this entire change. All pieces lie inside the triangle and in the grid. Each row and column change sums to zero. [SublinearStrip](lean/SublinearStrip.lean) checks the translations including their integer endpoints. By [SublinearDensity](lean/SublinearDensity.lean) the final symmetric matrix $J$ has exact row sums $w_i$, vanishes for $i+j\le K$ and satisfies on the triangle

$$
 1-\beta\le J_{ij}\le 1+\beta+g_i+g_j,\qquad
 \beta=8\lambda+12\delta<0.000081.
$$

For $K<i+j\le1.04K$ no positive translated piece contributes. In the upper bound replace $\beta$ by $12\delta-\lambda\mathbf1_{0.30K<i<0.40K}$.

## 2. Sampling

Fix $0<\tau<10^{-6}$ and let $K\to\infty$. Set $L=\lceil\tau K\rceil-1$ and retain $L<i\le K$. Write $H_i=\sum_{j>L}J_{ij}$ and $Z=\sum_{i>L}H_i$. Then

$$
 (1-10^{-5})i\le H_i\le w_i.
$$

Only rows $i>K-L$ lose any mass. There $g_i=0$, and the loss is at most $2L+\sum_j g_j\le 2L+2\delta K<10^{-5}i$. See [SublinearTruncation](lean/SublinearTruncation.lean).

Use the stationary Markov chain with probabilities $\pi_i=H_i/Z$ and transitions $P_{ij}=J_{ij}/H_i$. Take $m=\lfloor(1-\epsilon)cK^{p-1} Z\rfloor$ gaps with $0<\epsilon<1$, and put $\eta=\epsilon/4$. [SublinearChain](lean/SublinearChain.lean) proves $\pi_i P_{ij}=J_{ij}/Z=\pi_j P_{ji}$ and verifies the transition support.

Write $S=\{i:2i>K\}$ and let $\nu$ be uniform on $S$. Each allowed transition has probability at least $4/(5K)$ by the bounds on $J$ and $H_i\le i+2\delta K$. A lower-half letter must move to $S$, and an upper-half letter moves there with probability at least $2/5$. Since all transitions within $S$ are allowed and $|S|\ge K/2$, [SublinearMix](lean/SublinearMix.lean) gives $P^2(i,\cdot)\ge(4/25)\nu$. From any start, after skipping $g$ steps the total variation distance of the next $r$ letters from the stationary window law is at most $(21/25)^{\lfloor(g+1)/2\rfloor}$. This is at most $K^{-3}$ for $g=\lceil40\log K\rceil$.

### A finite window bound

Let $E$ be any Boolean test on $r\ge1$ letters with stationary mass $q$. Let $X$ count its hits at the first $n$ starts, with $n+r\le m+1$, and put $b=r+g$. For $t>0$, [SublinearAllWindows](lean/SublinearAllWindows.lean) proves

$$
 \Pr\{X\ge g+1+n(1+\eta)(q+2K^{-3})+t\}
 \le b\exp\left(-\frac{\log(1+\eta)t}{b}\right).
$$

Charge the first $g+1$ starts deterministically. Split the others by their zero-based start modulo $b$. In one class of size $N$, the conditional exponential moment of the next indicator at $\theta=\log(1+\eta)$ is at most $\exp(\eta(q+2K^{-3}))$, by the window bound from any restart. [SublinearSparse](lean/SublinearSparse.lean) factors the path weight at the prefix ending $g$ steps before the last window. Summing over continuations and iterating bounds the moment of the class count by $\exp(N\eta(q+2K^{-3}))$. Empty classes cause no problem. Since $\eta\le(1+\eta)\theta$, a violation requires a class with count at least $N(1+\eta)(q+2K^{-3})+t/b$. Apply the exponential bound and sum over the classes. This step uses no independence across classes.

For $0\le F\le1$, replace $q$ by its stationary mean and $X$ by the sum of $F$ over the same windows. [SublinearBounded](lean/SublinearBounded.lean) proves the same upper tail after adding $n/N$ to the threshold and multiplying the probability bound by $N$, for each positive integer $N$. Indeed, the $N$ tests $k<\lfloor NF\rfloor$, $0\le k<N$, sum to $\lfloor NF\rfloor$. Their combined mean is at most $N\mathbb EF$, and rounding loses at most one per start before division by $N$. A violation forces a violation for one of the tests. Applying this also to $1-F$ and rescaling gives $o(m)$ fluctuations in probability for any uniformly bounded fixed-window statistic with $n\le m$ and $m$ of order $K^{p+1}$. For fixed $\tau$ the uniform bound may depend on $\tau$. For a prescribed accuracy take $N$ large, $\eta$ small and $t$ a sufficiently small fixed multiple of $m$.

### Distances through $K$

Only single gaps contribute by [SublinearGaps](lean/SublinearGaps.lean). For every retained $i$, $m(1+\eta)H_i/Z\le(1-3\eta)c i^p$, while $f(i)\ge(1-\eta)c i^p$ eventually, uniformly since $i\ge\tau K$. The mixing correction $2m(1+\eta)/K^3$ is at most $8c$ since $Z\le2K^2$. Choose $t=\eta c\tau K^p$. Then $i^p\ge\tau K^p$ and $g+1+8c\le t$ eventually. Thus the window threshold is at most $f(i)$. The union over all letters costs at most $K^{-4}$ for large $K$ by [SublinearRate](lean/SublinearRate.lean), since $(\log K)^2=o(K^p)$.

## 3. Two or three gaps

For $d=K+u$, $1\le u\le K$, set $v=u/K$. Multiply stationary hit probabilities by $Z$. Pairs contribute at most

$$
 (1+\beta)(K-u+1)+4\delta K.
$$

For $v\le0.04$ the stronger bound is $(1+12\delta)(K-u+1)+4\delta K-\lambda(0.1K-2)$ by the strip construction. [SublinearPairBounds](lean/SublinearPairBounds.lean) sums over the full diagonal $u\le i\le K$ using nonnegativity for omitted endpoints.

Triples $(x,y,z)$, now integer letters, contribute $J_{xy}J_{yz}/H_y$ each. With $D_i=(K/i)^\delta$, each such weight is bounded above by

$$
 (1+0.00018)D_xD_y^2D_z/y
$$

because $1+g_i\le D_i$. For fixed $y$, a contributing triple has $K-y<x\le u-1$. Its first letter determines its last. Thus the number $N_y$ of triples is at most $\max(0,u-1+y-K)\le y(u-1)/K$, using $(K-y)(K-u+1)\ge0$. Summing $N_y/y$ gives at most $u-1$.

For the excess, $2D_x D_z\le D_x^2+D_z^2$. The maps $x\mapsto x+y-K$ and $z\mapsto z+y-K$ each inject the contributing triples into $[1,y]$ at fixed $y$. Their values are at most the corresponding original letters. By monotonicity and nonnegativity, [SublinearTriplePower](lean/SublinearTriplePower.lean) and [SublinearExcess](lean/SublinearExcess.lean) give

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

where $q_r$ is the stationary mass of an $r$-letter sum equal to $K+u$. [SublinearMargin](lean/SublinearMargin.lean) uses $(1+v)^p\ge1+0.9v$ and separates $25u\le K$ from $25u>K$. Four consecutive gaps exceed $2K$. [SublinearSegments](lean/SublinearSegments.lean) identifies the distance count exactly with the sum of the two window counts at $m-1$ and $m-2$ starts, respectively.

For each count use the window bound with $t=\eta cK^p/2$. The two main terms together are at most $(1-3\eta)c(K+u)^p$. Each remaining charge is at most $g+1+8c+t\le2t$ eventually, so the sum of thresholds is at most $f(K+u)$. Taking the union over $u$ and both lengths costs at most $2/K^4$. Including the single gaps, [Sublinear.through_two](lean/SublinearThroughTwo.lean) bounds the probability of any violation through $2K$ by $3/K^4$ for all sufficiently large $K$. This statement holds for every integer $m\ge2$ up to the chosen sample length.

## 4. Long distances

In this section enlarge $\beta$ to $81/10^6$, as in the Lean estimates. Fix $d>2K$. When the next gap at step $t$ is exposed, each earlier partial sum compatible with a hit specifies one candidate gap $k$. Let $N_t$ count candidates allowed by the current letter $i=X_{t-1}$. At most two are possible as in Part I. For $t\ge3$ the conditional hit probability is bounded by

$$
 B_t+F_t,\qquad
 B_t=N_t(1+\beta+g_i)/H_i,\quad
 F_t=\sum_{k\text{ candidate}} g_k/H_i .
$$

Earlier steps cannot hit. Write $S=[0.8K,0.96K]$ on the integer grid. If $2K<d\le2.1K$ and the last three gaps all lie in $S$, there is at most one candidate. A suffix of length one is too short, and three or more terms are too long. Thus replace $N_t$ in $B_t$ by two minus the indicator of this triple in that distance range for $t\ge4$, and by two otherwise. This upper bound is local. After multiplication by $Z$ its stationary expectation is at most

$$
 2K(1+\beta+2\delta)-\mathbf1_{d\le2.1K}\,0.15K(0.14)^2
$$

for $t\ge4$. Indeed, given $i\in S$, the preceding two letters are in $S$ with probability at least $0.14^2$ by reversibility and the row bounds. The sum of these upper bounds along the chain concentrates to within $o(m/K)$ by applying bounded-window concentration after multiplication by $K$.

We cannot bound $g_k$ uniformly as $\tau\downarrow0$. Instead condition on the history through $t-2$, ending with letter $z$. A contribution to $F_t$ needs $k\le K/2$ and hence $i>K/2$. Fix $k$ first. Since $d>2K$, deleting $k$ from a hit leaves a nonempty segment of sum $d-k$ ending at $i$. The two-candidate argument applied to the fixed history through $t-2$ and the target $d-k$ allows at most two distinct $i$. Summing first over these letters and then over $k$ uses only the transition probabilities given that history. Therefore

$$
 \mathbb E(F_t\mid X_1,\ldots,X_{t-2})
 \le 2\frac{1+\beta+g_z}{H_z}\frac{2\delta K}{0.49K}
 \le 9\delta\frac{1+\beta+g_z}{H_z}.
$$

Here $g_i=0$ and $H_i\ge0.49K$. The right-hand side summed along the chain is at most $10\delta mK/Z+o(m/K)$ with high probability by the same local concentration. For fixed $\tau$, $K F_t$ is bounded by a constant independent of $K,d$. The differences from these conditional expectations are martingale differences in the filtration through $t-1$. Azuma's inequality therefore gives errors at most $o(m/K)$ for the sums of $F_t$ simultaneously for $d\le mK$ (for example take error $m^{2/3}/K$).

The predictable totals are consequently below $1.999cK^p$ for $2K<d\le2.1K$ and below $2.001cK^p$ above that, with probability tending to one. Both allow fixed positive slack against $f(d)$ since $2^p>1.999$ and $2.1^p>2.001$. Use the joint exponential bound of Part I on the event of these predictable bounds, with a union bound over $d\le mK$. This proves simultaneous admissibility without conditioning future transitions on an event of high probability.

## 5. Removing the truncation

On the full grid $\sum_i w_i/K^2\to 1/(p+1)$ and $\sum_i i w_i/K^3\to1/(p+2)$ by Riemann sums. Removing the first $L$ rows and columns costs at most $2LK$ in total mass by symmetry and $w_i\le K$. Thus $Z/K^2\ge B_\tau+o(1)$ with $B_\tau=1/(p+1)-2\tau$. The retained first moment is bounded above by the full first moment. The diameter concentrates to within $o(mK)$ of $m\sum_{i>L} iH_i/Z$, hence is at most $((1-\epsilon)c/(p+2)+o(1))K^{p+2}$. For any $\rho>0$ take

$$
 K=\left\lceil\left(\frac{(1+\rho)n}{(1-\epsilon)c B_\tau}\right)^{1/(p+1)}\right\rceil.
$$

Then $m\ge n-1$ eventually, so retain the first $n$ marks. Let $\rho,\epsilon,\tau$ decrease to zero after taking the limsup. This gives the claimed upper bound. The lower bound follows by taking the cheapest $n-1$ single gaps since $\sum_{i\le K} f(i)\sim cK^{p+1}/(p+1)$ and $\sum_{i\le K} i f(i)\sim cK^{p+2}/(p+2)$. $\square$
