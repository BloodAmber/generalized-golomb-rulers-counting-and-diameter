# Exact greedy diameters and a relative enumeration theorem above linear growth

Part III. Research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed.

[Theorems 5 and 6 in Lean](lean/PowerMarks.lean) use a [discrete scaling argument](lean/superlinear.md) and append small partial layers directly. The estimates below also allow the reinsertion construction in Section 5. The current proof for overlapping windows removes the logarithmic loss in the earlier PDF.

For $f:\mathbb N_{>0}\to\mathbb Z_{\ge0}$ write $D_f(n)$ for the minimum diameter of an $n$-element set of integers having at most $f(d)$ pairs at each distance $d>0$. Assume only

$$
 f(d)\sim c d^p,\qquad c>0,\quad p>1.
$$

The asymptotic diameter was obtained by [van Doorn and Gupta, Theorem 1](https://arxiv.org/abs/2612.08564). We prove eventual exact equality with the greedy lower bound, including incomplete final layers. At full layers we give a relative enumeration and show that the adjacency constraint alone is asymptotically sufficient for a uniform random ordering of the cheapest gaps. There is no monotonicity hypothesis.

**Theorem 5.** Put $m=n-1$, and write $m=\sum_{i=1}^K f(i)+t$, $0\le t<f(K+1)$. For every sufficiently large $n$,

$$
 D_f(n)=\sum_{i=1}^K i f(i)+(K+1)t.
$$

**Theorem 6.** Suppose $t=0$. List the $m$ cheapest gaps as $w_1\le\cdots\le w_m$, including repetitions, and put $R_j=\#\{k:w_k+w_j\ge K+1\}$. Up to translation (with the two orientations retained when distinct), the number of minimizers is

$$
 \frac{\prod_{j=1}^m(R_j-j+2-\mathbf1_{2w_j\ge K+1})}{\prod_{i=1}^K f(i)!}
 \left(1-\varepsilon_K\right).
$$

Here $0\le\varepsilon_K\le \exp(-c_0 K^p)$ for some constant $c_0>0$ and all sufficiently large $K$. The fraction is the exact count of gap words with this inventory and adjacent sums at least $K+1$. The error bounds the proportion failing any other distance test. The implied positive constants can depend on $f$.

A [separate sharpness argument](sharpness.md) gives a matching lower bound $\exp(-C K^p)$ for the rejected fraction. The [combined Lean theorem](lean/SharpRejection.lean) gives both bounds for the same normalized point-set count.

## 1. The adjacency model

Use one of two inventories $b_i$ with threshold $T$ and alphabet $1,\ldots,B=T-1$.

* For $t=0$, take $T=K+1$ and $b_i=f(i)$.
* For $t>0$, take $T=K+2$, $b_1=0$, $b_i=f(i)$ for $2\le i\le K$, $b_{K+1}=t$. We will reinsert the missing $f(1)$ units.

Let $M=\sum b_i$, $S_i=\sum_{j\le i} b_j$, $S_0=0$. In this part a letter is the gap itself. Allowed transitions satisfy $i+j\ge T$. Put

$$
 G_i=M-S_{i-1}-S_{T-i-1}=G_{T-i},\qquad 1\le i\le B.
$$

We record some estimates, uniformly in the partial layer. For $2\le i\le T/2$, $G_i\asymp iK^p$. For $i=o(K)$ in this range the upper tail starting at $T-i$ contains at least $i-1$ full terms of order $K^p$, while $S_{i-1}=O(i^{p+1})$. On compact subintervals of $0<x<1$, $i/K\to x$ gives

$$
 G_i/(cK^{p+1})\to g(x)=\frac{1-x^{p+1}-(1-x)^{p+1}}{p+1}>0
$$

uniformly in the Riemann-sum sense. These arguments also show $G_i-b_i\gg K^p$ for $i\le T/2$, except possibly $i=1$ in the partial case where $b_1=0$. At the other end $G_i-b_i=G_{T-i-1}-b_{T-i-1}$ for $i<B$. In particular all $G_i$ are positive ($G_1=b_B$), and $G_i-b_i>0$ for $i<B$. Every nonuniversal occupied type, meaning one that cannot point to all occupied types, satisfies $G_i-b_i\gg K^p$. The possible exception $i=B-1$ in the partial case is universal since $b_1=0$.

**Counting paths.** Label all $M$ letters distinctly. Adjoin a dummy vertex compatible with everything, and construct a single directed cycle by assigning the successors of the ordinary letters in increasing order of weight, breaking ties by labels. The dummy is assigned last. At step $j$ there are $R_j-j+2$ unused compatible targets, with $R_j$ computed in the current inventory and threshold. All earlier targets are compatible by nesting. We must exclude the head of the current path precisely when $2w_j\ge T$. Indeed a singleton can close exactly under that condition. For a nonsingleton the first arc of the path goes to a letter of weight at most $w_j$ (its target either already has an assigned exit or is the current letter). Its source is therefore compatible with the current letter. Conversely when $2w_j<T$ there can be no earlier incoming arc to it. The dummy has no assigned exit and cannot head a nonsingleton path. Avoiding premature cycles leaves one path, closed uniquely by the dummy. Cutting there and forgetting labels proves the exact fraction in Theorem 6.

## 2. Symmetric scaling

There are masses $a_i\ge0$ such that, with $H_i=\sum_{j\ge T-i}a_j$ and $A=H_B$,

$$
 a_iH_i=b_i,\qquad H_i H_{T-i}=G_i.
$$

Indeed first set $h_B=1$ and determine $h_{i-1}/h_i=1-b_{T-i}/G_i$ for $2\le i\le B$. The ratios are positive by Section 1. The product $h_i h_{T-i}/G_i$ is independent of $i$ by $G_i-b_{T-i}=G_{i-1}-b_{i-1}$. Scale all $h_i$ by the same positive constant to obtain $H_i H_{T-i}=G_i$. With $H_0=0$, the increments $H_i-H_{i-1}=b_{T-i}/H_{T-i}$ give the assertion also at $i=1$.

For $i/K\to x\in(0,1)$ we have

$$
 h_i=\frac{H_i}{A}=\prod_{j=1}^{T-i-1}(1-b_j/G_j)
 \longrightarrow h(x)=\exp\left(-\int_0^{1-x}\frac{z^p}{g(z)}\,dz\right).
$$

Indeed near zero the sum of ratios up to $\epsilon K$ is $O(\epsilon^p)+o(1)$ by the estimates above (the partial first term vanishes). Away from zero and one use uniform Riemann sums and $\log(1-z)=-z+O(z^2)$. Convergence is uniform on compact subintervals, and $h_i\to1$ when $i/K\to1$. Taking $i$ near the midpoint gives $A^2\asymp K^{p+1}$ with a positive limiting ratio. Also $h_i\ge G_i/A^2\gg i/K$ for $2\le i\le T/2$, and for $i=1$ in the full case.

The strict inequality $h(x)>x$ for $0<x<1$ follows from

$$
 g(x)>x(1-x)^p.
$$

In fact $(1-x)^p(1+px)+x^{p+1}$ decreases strictly as a function of $p\ge1$ (differentiate the first term using $\log(1-x)<-x$), and equals one at $p=1$. Thus $(\log h)'=(1-x)^p/g(x)<1/x$ and $h(1)=1$. Consequently

$$
 A\max_i a_i=(1+o(1))cK^p.
$$

To check the endpoints, $Aa_i=b_i/h_i$ is $O(K i^{p-1})$ at occupied small indices, and is at most $(1+o(1))cK^p$ near the top, with equality asymptotically at $K$. In the interior $Aa_i/(cK^p)\to x^p/h(x)<1$ uniformly on compact subintervals. There $a_i/A\asymp1/K$.

## 3. Conditioning on the inventory

All asymptotic estimates below are uniform over the admissible partial layers. On occupied letters start a stationary Markov chain with $\pi_i=b_i/M$ and $P_{ij}=\mathbf1_{i+j\ge T}a_j/H_i$. Detailed balance is immediate.

Every allowed word with the specified inventory has probability

$$
 \frac{H_{\mathrm{first}}H_{\mathrm{last}}}{M}\prod_{b_i>0}(a_i/H_i)^{b_i}.
$$

The prefactor and its inverse are polynomially bounded by Section 2. The probability of obtaining the inventory is at least $\exp(-O(K\log K))$. To prove this, take the $M$ labelled copies and their zero-one compatibility matrix $C$. Multiply each row and each column of type $i$ by $1/H_i$. The result is doubly stochastic, because $b_j/H_j=a_j$. The van der Waerden permanent theorem gives

$$
 \operatorname{per} C\ge(M!/M^M)\prod H_i^{2b_i}.
$$

By nested neighborhoods $\operatorname{per}C=\prod_j(R_j-j+1)$. By the dummy construction there are at least this many labelled linear words, hence at least $\operatorname{per}C/\prod b_i!$ ordinary words. Multiplying by the word probability leaves, apart from a polynomial factor, at least $(M!/M^M)\prod_{i:b_i>0}(b_i^{b_i}/b_i!)$. Stirling's bounds give the claim. In particular any event on words with this inventory of unconditioned probability at most $\exp(-\Omega(K^p))$ has at most that same order of probability under the uniform adjacency model, since $p>1$. Indeed conditioning costs at most $\exp(O(K\log K))$, and the ratio of the largest and smallest conditional word probabilities is polynomially bounded by the endpoint factors.

## 4. All other distances have slack

For $T\le d<2T$ only pairs and triples can sum to $d$. Write $u=d-T$ and $a_*=\max_i a_i$. Multiply the stationary probability of a hit at a specified start by $M$. Pairs contribute at most $a_* H_{T-u-1}$, since the first letter must exceed $u$. For triples $(x,y,z)$ we have $x,z\le u$ and the weight is $a_x a_y a_z/H_y$. Given $y$, the eligible $x$ must satisfy $T-y\le x\le u$. Their mass is at most $(H_y-H_{T-u-1})_+$, where $r_+=\max(r,0)$. Thus all triples together contribute at most

$$
 a_*\sum_{b_y>0} a_y (1-H_{T-u-1}/H_y)_+
 \le a_* (A-H_{T-u-1}).
$$

The combined bound is $a_* A\sim cK^p$. It has a fixed fractional saving for $0\le u\le K/10$. Indeed for pair starts $0.4K\le x\le0.5K$, the required second letter $d-x$ stays in a compact interior interval on the normalized scale, so $a_{d-x}\le(1-\epsilon)a_*$ by Section 2. The mass of these starts is $\gg A$. For $u>K/10$ the capacity itself is larger by a fixed factor. Thus at every such distance the expected count is below $f(d)$ by at least $\epsilon' K^p$ with $\epsilon'>0$ independent of $t,d$.

**Overlapping windows with prescribed counts.** We give a finite estimate since the inventory dependence matters. Write $s(x,y,z)$ for the indicator that $x+y=d$ or $x+y+z=d$. The two equalities are mutually exclusive. Put

$$
 h(x,y)=\sum_z P_{yz}s(x,y,z),\qquad
 q(x)=\sum_y P_{xy}h(x,y),\qquad S=\sum_x b_xq(x).
$$

The preceding bound is precisely a bound on $S$. Let $F$ count hits in full three-letter windows. One final pair may be missed. For any $V\ge S$, $V>0$, and $\eta>0$ we claim

$$
 \Pr\{\text{inventory }b,\ F>S+\eta V\}
 \le \exp\left(-\tfrac12 V[(1+\eta)\log(1+\eta)-\eta]\right).
$$

To prove this, fix $t>0$, write $\lambda=e^t-1$ and $L(x,y)=\log(1+\lambda h(x,y))$. On a prefix $w$ of length $j\ge1$ use the weight

$$
 Z(w)=\exp\left(\frac{t F(w)+L(w_{j-1},w_j)
                -\lambda\sum_{i<j}q(w_i)}2\right),
$$

where the $L$ term is zero for $j=1$. Thus $Z=1$ initially. Conditional on a prefix ending in $x,y$, appending $z$ multiplies $Z$ by the geometric mean of

$$
 \exp(t s(x,y,z)-L(x,y)),\qquad
 \exp(L(y,z)-\lambda q(y)).
$$

The first factor has conditional mean one by the indicator identity, and is replaced by one when $j=1$. The second has conditional mean $(1+\lambda q(y))e^{-\lambda q(y)}\le1$. Their geometric mean is bounded by their arithmetic mean even though both use the same $z$. Iteration gives $\mathbb E Z\le1$.

On the inventory event the sum of $q$ over **all** letters equals $S$, so the truncated sum is at most $S$. The pending $L$ is nonnegative. On the event in the claim,

$$
 2\log Z \ge t\eta V-(\lambda-t)S
 \ge [t(1+\eta)-\lambda]V.
$$

Taking $t=\log(1+\eta)$ and applying Markov's inequality proves the estimate. In particular $V$ can be a constant multiple of $K^p$, and $\eta$ a fixed positive constant small enough to retain half the available slack, including the single omitted pair. The exponent is then $-\Omega(K^p)$. The proof never conditions the transition law on the final inventory.

For $d\ge2T$ expose letters from left to right. At most two earlier partial sums can produce a new pair at distance $d$, as any two successive gaps sum to at least $T>B$. Given the previous letter $i$, the conditional probability is at most $2a_*/H_i$. On the event of the prescribed inventory the predictable total is bounded by

$$
 2a_*\sum_i b_i/H_i=2a_* A\sim 2cK^p.
$$

Here the sum is over occupied letters. The first letter creates no hit. The capacity is at least $(2^p-o(1))cK^p$. Since $2^p>2$, the exponential supermartingale of Part I, Section 3, bounds the probability of both the inventory and loss of a sufficiently small fixed slack $\epsilon'' K^p$ by $\exp(-\Omega(K^p))$ for each distance. This applies on the event of a bounded predictable total and does not condition the transitions on the inventory. There are only $O(K^{p+2})$ distances to check.

By Section 3 these estimates transfer to uniform adjacency words. For the full layer, every distance below $T$ is already saturated by individual letters, so adjacency is necessary. All other constraints now hold with the probability asserted in Theorem 6. This proves that theorem and the full-layer case of Theorem 5.

## 5. Incomplete layers

Only the $t>0$ inventory needs attention. If $f(1)=0$ we are done, since distances below $T$ come only from single gaps. Otherwise let $j=K$ when $t\le f(K+1)/2$, and $j=K+1$ otherwise. Then $b_j\gg K^p$ and $a_j\asymp A/K$. The expected number of consecutive pairs $(j,j)$ in the stationary experiment is of order $K^{p-1}$. We need only a fixed number of these pairs, but conditioning could cost more than that expectation. We therefore use a direct insertion argument instead.

Count triples with center $j$ and both neighbors in $[0.7K,0.8K]$. Reversibility and conditional independence of past and future show that their expected number is $\gg K^p$, since each neighbor lands there with probability bounded below. The same residue-class argument as in Section 4, using lower conditional probabilities and negative exponential moments, gives $\gg K^p$ such occurrences after transfer, with probability tending to one. Select $2f(1)$ such centers at mutual index distances at least five. Pair them up, and for centers $s,s'$ in one pair exchange the letters at $s+1$ and $s'$. At $s'$ the new letter and both neighbors are at least $0.7K$. At $s+1$ the replacement is larger. Thus adjacency persists and we have $f(1)$ disjoint pairs $(j,j)$. Insert a unit gap inside each.

These edits have bounded cost per distance. A run of sum $d$ in the original or edited word has length $O(1+d/K)$, since apart from boundedly many edited adjacencies, disjoint pairs have sum at least $T$. At a fixed join, each possible start gives at most one run. With only $O_f(1)$ joins and edited letters, the increase in the count is $O_f(1+d/K)$. For $T\le d\le 2T$ this is bounded, and above $2T$ the long-distance argument can and will retain slack proportional to $d^p$: use a threshold $(1-\epsilon_0)f(d)$ with $(1-\epsilon_0)2^p>2$ in that same exponential estimate. This absorbs the cost uniformly.

Below $T$, the only new nonsingleton sums possible are $K+1$ when $j=K$, at most $2f(1)$ of them. Indeed each inserted unit has both neighbors equal to $j$ and all other adjacent sums are at least $T$. In that case $f(K+1)-t\ge f(K+1)/2$ suffices. Thus the edited word realizes the full greedy inventory. The sum of the cheapest gaps is a lower bound for any ruler by the one-gap capacities, proving Theorem 5. $\square$
