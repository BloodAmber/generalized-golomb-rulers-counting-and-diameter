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

Use a stationary Markov chain with probabilities $H_i/Z$ and transitions $J_{ij}/H_i$. Take $m=\lfloor(1-\epsilon)cK^{p-1} Z\rfloor$ gaps for fixed small $\epsilon>0$. Two steps minorize a common measure with uniformly positive mass: the first step reaches the upper half with probability bounded below, and from there every letter strictly above half has probability at least a constant times $1/K$. The bounded-window concentration argument of [Part I](README.md) applies. In particular, any bounded fixed-window statistic summed over the sample differs from its expectation by $o(m)$ in probability. For fixed $\tau$ the bound on the statistic may depend on $\tau$.

For counts of rare fixed-window hits with stationary probability $O(1/K)$ one has simultaneous deviations $o(K^p)$ in probability over polynomially many tests. Split into residue classes modulo $C\log K$ rounded up. Conditional on earlier windows of a class the hit probability differs from stationarity by $O(K^{-3})$ for $C$ large, by mixing. Iterating conditional exponential moments as for independent Bernoulli trials gives tails $\exp(-\Omega(K^p/\log K))$ for deviations by any fixed fraction of $K^p$. Throughout, fix $\epsilon,\tau$ before taking $K$ large. This proves the constraints through $d=K$ since only singles contribute and their means are at most $(1-\epsilon)c d^p+o(K^p)$ uniformly for retained gaps.

## 3. Two or three gaps

For $d=K+u$, $1\le u\le K$, set $v=u/K$. Multiply stationary hit probabilities by $Z$. Pairs contribute at most

$$
 (1+\beta)(K-u+1)+4\delta K.
$$

For $v\le0.04$ the stronger bound is $(1+12\delta)(K-u+1)+4\delta K-\lambda(0.1K-2)$ by the strip construction.

Triples $(x,y,z)$, now integer letters, contribute $J_{xy}J_{yz}/H_y$ each. With $D_i=(K/i)^\delta$, each such weight is bounded above by

$$
 (1+0.00018)D_xD_y^2D_z/y
$$

because $1+g_i\le D_i$. With all $D_i$ replaced by one, the sum of $1/y$ is at most $u-1$: $x,z\le u-1$, and summing first over $y>K-x$ gives $a_x=\sum_{y=K-x+1}^K 1/y$ as an upper bound. These $a_x$ increase, and $\sum_{x=1}^K a_x=K$ by reversing the summation. The first $u-1$ terms therefore sum to at most $u-1$.

The excess from the powers is at most $10\delta K$. Indeed for fixed $y$ the possible $x$ are distinct and number at most $y$, and likewise for $z$. By Cauchy–Schwarz and the decreasing-power sum estimate of Section 1,

$$
 \sum_{x,z}(D_xD_y^2D_z-1)
 \le D_y^2\sum_{i=1}^y (K/i)^{2\delta}-y
 \le y\left(\frac{(K/y)^{4\delta}}{1-2\delta}-1\right).
$$

In the first inequality pad the two lists to length $y$ by distinct unused indices on each side: each added summand is nonnegative. Divide by $y$ and sum, using $((1-2\delta)(1-4\delta))^{-1}-1\le10\delta$.

Consequently the total divided by $K$ is at most $1+0.00018v+27\delta-0.1\lambda+o(1)$ for $v\le0.04$, and at most $1+0.0003+o(1)$ otherwise. Both are below $(1+v)^p$ by a fixed margin since the latter is at least $1+0.9v$. Four gaps already exceed $2K$. Apply rare-window concentration, extending the sequence by two extra letters to handle the last starts.

## 4. Long distances

Fix $d>2K$. When the next gap at step $t$ is exposed, each earlier partial sum compatible with a hit specifies one candidate gap $k$. Let $N_t$ count candidates allowed by the current letter $i=X_{t-1}$. At most two are possible as in Part I. For $t\ge3$ the conditional hit probability is bounded by

$$
 B_t+F_t,\qquad
 B_t=N_t(1+\beta+g_i)/H_i,\quad
 F_t=\sum_{k\text{ candidate}} g_k/H_i .
$$

Earlier steps cannot hit. Write $L=[0.8K,0.96K]$ on the integer grid. If $2K<d\le2.1K$ and the last three gaps all lie in $L$, there is at most one candidate. A suffix of length one is too short, and three or more terms are too long. Thus replace $N_t$ in $B_t$ by two minus the indicator of this triple in that distance range for $t\ge4$, and by two otherwise. This upper bound is local. After multiplication by $Z$ its stationary expectation is at most

$$
 2K(1+\beta+2\delta)-\mathbf1_{d\le2.1K}\,0.15K(0.14)^2
$$

for $t\ge4$. Indeed, given $i\in L$, the preceding two letters are in $L$ with probability at least $0.14^2$ by reversibility and the row bounds. The sum of these upper bounds along the chain concentrates to within $o(m/K)$ by applying bounded-window concentration after multiplication by $K$.

We cannot bound $g_k$ uniformly as $\tau\downarrow0$. Instead condition on the history through $t-2$, ending with letter $z$. A contribution to $F_t$ needs $k\le K/2$ and hence $i>K/2$. Each candidate uses a suffix sum through $t-2$ followed by $i,k$. That suffix sum lies in an interval of width at most $2K$; there are at most four such suffixes since each two gaps sum to more than $K$. For each fixed suffix, different $i$ give distinct $k$. Therefore

$$
 \mathbb E(F_t\mid X_1,\ldots,X_{t-2})
 \le 4\frac{1+\beta+g_z}{H_z}\frac{2\delta K}{0.49K}
 \le 17\delta\frac{1+\beta+g_z}{H_z}.
$$

Here $g_i=0$ and $H_i\ge0.49K$. The right-hand side summed along the chain is at most $18\delta mK/Z+o(m/K)$ with high probability by the same local concentration. For fixed $\tau$, $K F_t$ is bounded by a constant independent of $K,d$. The differences from these conditional expectations are martingale differences in the filtration through $t-1$. Azuma's inequality therefore gives errors at most $o(m/K)$ for the sums of $F_t$ simultaneously for $d\le mK$ (for example take error $m^{2/3}/K$).

The predictable totals are consequently below $1.999cK^p$ for $2K<d\le2.1K$ and below $2.001cK^p$ above that, with probability tending to one. Both allow fixed positive slack against $f(d)$ since $2^p>1.999$ and $2.1^p>2.001$. Use the joint exponential bound of Part I on the event of these predictable bounds, with a union bound over $d\le mK$. This proves simultaneous admissibility without conditioning future transitions on an event of high probability.

## 5. Removing the truncation

On the full grid $\sum_i w_i/K^2\to 1/(p+1)$ and $\sum_i i w_i/K^3\to1/(p+2)$ by Riemann sums. Removing the first $L$ rows and columns costs at most $2LK$ in total mass by symmetry and $w_i\le K$. Thus $Z/K^2\ge B_\tau+o(1)$ with $B_\tau=1/(p+1)-2\tau$. The retained first moment is bounded above by the full first moment. The diameter concentrates to within $o(mK)$ of $m\sum_{i>L} iH_i/Z$, hence is at most $((1-\epsilon)c/(p+2)+o(1))K^{p+2}$. For any $\rho>0$ take

$$
 K=\left\lceil\left(\frac{(1+\rho)n}{(1-\epsilon)c B_\tau}\right)^{1/(p+1)}\right\rceil.
$$

Then $m\ge n-1$ eventually, so retain the first $n$ marks. Let $\rho,\epsilon,\tau$ decrease to zero after taking the limsup. This gives the claimed upper bound. The lower bound follows by taking the cheapest $n-1$ single gaps since $\sum_{i\le K} f(i)\sim cK^{p+1}/(p+1)$ and $\sum_{i\le K} i f(i)\sim cK^{p+2}/(p+2)$. $\square$
