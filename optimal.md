# Entropy at the exact minimum diameter

Companion to [Counting linear-multiplicity rulers](README.md). Research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed.

[Lean proof of the count](lean/PointCount.lean) · [Lean proof of the two TV limits](lean/OrientationRule.lean) · [Counting proof guide](lean/attainment.md) · [Integral comparison](lean/rounding.md)

## Result and scope

An LM ruler is a finite set of integers in which each positive difference $d$ has at most $d-1$ representations. Write $L(n)$ for the minimum diameter of an $n$-mark LM ruler and $E(n)$ for the number attaining that diameter up to translation and reflection. This is the second counting question in [Gupta and O'Bryant, Section 7, Problem 5](https://arxiv.org/abs/2605.14229v2).

**Theorem 3.** With $m=n-1\to\infty$,

$$
 \log E(n)=\frac m2(\log(2m)-1)+O(m^{37/40}).
$$

Moreover the local gap law of Theorem 2 of the companion holds for uniform diameter minimizers, with normalization $\sqrt{2m}$, even if one chooses a representative orientation arbitrarily for each reflection class.

The result gives two terms in the logarithm, not a relative asymptotic for $E(n)$. The proof constructs exponentially many rulers attaining the greedy diameter for every sufficiently large $n$. The [exact diameter result of Williams](https://doi.org/10.5281/zenodo.24362078) treats every size. We do not need its proof or computational certificates.

Write $m=K(K+1)/2+t$, $0\le t\le K$. The cheapest possible gap inventory consists of $i$ copies of $i+1$ for $1\le i\le K$, then $t$ copies of $K+2$. Indeed each single gap uses one representation of its own length. Its cost is

$$
 D=K(K+1)(K+2)/3+t(K+2).
$$

We will attain $D$. Consequently the companion's upper bound applied to the interval $[0,D]$ gives the required upper estimate since $(3(D+1))^{1/3}=K+O(1)$ and $m=K^2/2+O(K)$. The companion's exponential exceptional-set bound for fixed local tests will then give the local law by dividing by our matching lower bound. Changing the normalization by a factor tending to one is harmless since every minimizing gap is at most $K+2$ by the forced inventory.

## 1. Balanced graph and random circuits

Use letters $i$ of weight $w(i)=i+1$. On $1,\ldots,K$ include each arc $i\to j$ with $i+j>K$, loops included. If $t>0$, introduce letter $v=K+1$ and replace each of the $t$ arcs

$$
 i\to K+1-i,\qquad 1\le i\le t,
$$

by $i\to v\to K+1-i$. The graph is simple as a directed graph, with equal indegree and outdegree $b_i=i$ at every old vertex and $b_v=t$ when present. There are $m$ arcs. Adjacent weights sum to at least $K+3$.


**Randomizing the arc counts.** The simple graph will serve as the *base graph*. To recover the entropy lost by prescribing every adjacent pair exactly once, put $U=\lfloor K^{17/20}\rfloor$ and $b=\lfloor K^{2/5}\rfloor$. Partition the old rows and columns into consecutive blocks of size $b$, leaving incomplete blocks alone. Randomize a full square of blocks only when every cell $(i,j)$ has

$$
 U<i,j<K,\qquad i+j>K+1+U.
$$

All other cells stay fixed. In each selected square give each row $b$ outgoing slots and each column $b$ incoming slots, and match the $b^2$ slots on the two sides by a uniform bijection, independently between squares. Let $A_{ij}$ count arcs, distinguished by labels when doing probability calculations. Both degrees and the adjacent weight lower bound are unchanged. The loop at $K$ remains unique. If there are $p$ selected squares, $pb^2=m-o(m)$, since only $O(K(U+b+1))$ base arcs are outside the squares.

Two elementary facts about a square will be used. For a feasible count matrix the probability mass is

$$
 \frac{(b!)^{2b}}{(b^2)!}\prod_{i,j}\frac{1}{A_{ij}!}.
$$

Indeed allocate each row's slots to columns, then assign each column's incoming slots. For prescribed multiplicities $l_{ij}$ with total $s$, row sums $l_i$ and column sums $l'_j$, counting choices of ordered distinct slots gives

$$
 \mathbb E\prod_{i,j}(A_{ij})_{l_{ij}}
 =\frac{\prod_i(b)_{l_i}\prod_j(b)_{l'_j}}{(b^2)_s}
 \le \exp(O(s^2/b^2))\quad(s=o(b)).
$$

Here $(a)_l$ denotes a falling factorial. In particular each random cell has mean one, bounded second moment and probability at most $2/\lceil\log K\rceil!$ of reaching $\lceil\log K\rceil$ for large $K$.

**Regular graphs.** With probability bounded below by a positive constant the following hold simultaneously.

1. Every arc multiplicity is at most $\lceil\log K\rceil$.
2. Every old row $i\ge0.99K$ has at least $0.56K$ distinct destinations.
3. $\sum A_{ij}^2/(b_i b_j)$ is bounded by an absolute constant.

The first follows by a union bound. For the second, in a selected square a given cell is empty with probability at most $(1-1/b)^b\le e^{-1}$ by sampling without replacement. Fixed occupied cells contribute deterministically. The expected support in such a row is thus at least $(1-e^{-1})0.99K$. The support contributions of distinct column blocks are independent, each in $[0,b]$, so Hoeffding's inequality gives failure probability $\exp(-\Omega(K/b))$ per row. For the third, the expectation is bounded using the second moments. On base arcs with $i\le K/2$ the sum of $1/(ij)$ is at most $2/K$ per row, and similarly for small $j$. Other old arcs cost at most $4/K^2$ each. Each new star costs at most one in total. Apply Markov's inequality with a sufficiently large constant.

**Tour model.** Independently at each vertex take a uniform bijection from incoming arcs to outgoing arcs. The resulting successor permutation on arcs partitions them into directed circuits. Conditional on getting a single circuit, read its tail letters cyclically, starting at the fixed loop $K\to K$. The resulting word has precisely the required inventory. Each resulting letter word comes from exactly $\prod_{i,j}A_{ij}!$ single-circuit systems, by assigning the parallel arc labels to their occurrences. The word determines the count matrix.

**Single-circuit probability.** On each regular graph this event has probability at least $a/m$ for an absolute $a>0$, uniformly in $t$ for large $K$. Here are details to keep track of the cost of conditioning.

Let $P$ be the random walk choosing an outgoing arc uniformly, and $B=\operatorname{diag}(b_i)$. Write $H=\{\lceil 0.99K\rceil,\ldots,K\}$. From any old state $i\ge2$, a fixed positive fraction of the exits go to $H$. Indeed in the base graph these neighbors are the largest letters, apart from at most one removed lowest neighbor. In the randomized graph full column blocks inside $H$ retain their total, losing at most $b$ exits at the boundary for rows with $i>U$. Smaller rows are fixed. The new vertex also sends a fixed fraction into $H$, and state 1 goes to $K$ or to the new vertex. Thus every state reaches $H$ in two steps with probability bounded below absolutely. Two rows in $H$ have at least $0.12K-1$ common destinations by regularity, each carrying probability at least $1/K$. Running two chains independently for two steps and then coupling maximally therefore gives a uniform positive probability of meeting in three steps from any two states. Hence 1 is simple and $|\lambda|\le1-\epsilon$ for all other eigenvalues, by total variation contraction. The stationary probabilities are $b_i/m$ by balance, so every state lies in the unique recurrent class.

The squared eigenvalue moduli sum to at most the squared Frobenius norm of $B^{1/2}PB^{-1/2}$ by unitary Schur triangularization. This is bounded by regularity. Also $\operatorname{tr}P=O(1)$ on imposing the further regularity condition $\operatorname{tr}P\le 20$, which costs at most $1/10$ in probability by Markov's inequality since only old $i>K/2$ can have loops and their expected multiplicities equal one. Take condition 3 to cost at most $1/10$ as well. Thus
$$
 \log\left|\prod_{\lambda\ne1}(1-\lambda)\right|
 =-\Re\sum_{\lambda\ne1}\lambda+O_\epsilon\left(\sum_{\lambda\ne1}|\lambda|^2\right)=O(1).
$$

For clarity, by the directed matrix-tree theorem the number $\tau$ of spanning in-trees rooted at a fixed vertex is a principal cofactor of $B(I-P)$. It is root-independent by balance (both row and column sums vanish and the rank is one below full). The sum of principal cofactors of $I-P$ is the product of its nonzero eigenvalues, by the linear coefficient of its characteristic polynomial. Thus this product equals $m\tau/\prod b_i$. By the BEST theorem the number of tours with fixed first arc is $\tau\prod (b_i-1)!$. Dividing by $\prod b_i!$ proves the probability bound. These conventions also follow by choosing the last exit toward the root at each nonroot vertex and ordering the remaining exits, with the root's first exit fixed. Balance and those last exits prevent a premature stop.

## 2. Short sums

We count cyclic runs, which upper bound all linear counts after cutting. Through distance $K+2$ only single letters occur and their counts satisfy the constraints. For $d=K+3+u$, $0\le u\le U$, only pairs and triples are possible. All such pairs are frozen by the square selection rule. In any such triple the outer letters are at most $u-1$, so both arcs are frozen as well. At $u=0$ at most $K$ pairs occur, and at $u\ge1$ there are at most $K-u+2$ pairs, since at most two new arcs have that weight. The triple budget for $u\ge1$ is therefore at least $2u$.

A triple $(x,y,z)$ of sum $d$ has $x+y+z=K+u$ and hence $x,z\le u-1$. None occur for $u=0,1$. For fixed $y$ the candidate transitions from incoming arc to outgoing arc form a partial matching, since specifying $x$ fixes $z$ and conversely. Let $s_y$ be its size. If $T_y$ counts hits of this partial matching in the random bijection, then for $r\le b_y$,

$$
 \mathbb E (T_y)_r=(s_y)_r/(b_y)_r\le (s_y/b_y)^r,
$$

with falling factorials, and higher moments vanish. Consequently by expanding $(1+z)^{T_y}$ for $z\ge0$ and using independence, any sum of these variables has moment generating function bounded by that of a Poisson variable of the same mean.

The sum over old middle letters has mean at most

$$
 \sum_{x=1}^{u-1}\sum_{y=K+1-x}^K 1/y\le u-1
$$

by the increasing partial-average argument of Section 3 of the companion. The new middle letter contributes mean at most one. Thus for $u\ge C\log K$ the probability of exceeding $2u$ is at most $(e/4)^u$ by the exponential bound. Choose $C$ sufficiently large. For $2\le u<C\log K$ the new vertex contributes at most $u-1$ hits deterministically. Exceeding $2u$ requires at least $u+2$ old hits, whose mean is at most $u^2/(K-u)$. The Poisson bound gives probability at most $(eu^2/((K-u)(u+2)))^{u+2}$. Summed over the short range and the preceding logarithmic tail, failure has probability $o(K^{-2})$ before conditioning.

## 3. Intermediate sums via disjoint paths

Take $K+4+U\le d\le 20K(\log K)^2$ and $q=\lceil 50(\log K)^2\rceil$. Since each pair has weight at least $K+3$, a run of weight $d$ has at most $q$ letters. We first count such paths in the stationary Markov chain on the **simple base graph** with uniform outgoing transitions and stationary probabilities $b_i/m$.

Let $W_d$ be $m$ times the probability that a run starting at a fixed time has weight $d$ (some length from 1 through $q$). The lengths are mutually exclusive. By stationarity and summing over lengths we may instead count runs ending at a fixed time. Condition on the entire past before the final letter, whose immediately preceding letter is $i$. Among suffix sums of the past at most two lie in $[d-(K+2),d-2]$, since two consecutive weights sum to at least $K+3$. Each such suffix specifies at most one possible final letter, with probability at most $1/b_i$. Thus $W_d\le 2(K+1)$.

There is absolute $\eta>0$ such that

$$
 W_d\le (1-\eta)(d-1) \qquad (2K+4\le d\le20K(\log K)^2).
$$

Indeed this follows already for $d>2.1K$ for large $K$. Otherwise, if the previous three letters all lie in $J=[\lceil0.85K\rceil,\lfloor0.90K\rfloor]$, the first suffix weight is too small, and three or more are too large. At most one candidate remains. Given $i\in J$, the previous two letters both belong to $J$ with probability at least $(|J|/K)^2$ by the reversed walk (uniform over incoming arcs, with all arcs within $J$ present). Thus the improvement to $2(K+1)$ is at least $|J|^3/K^2$, a fixed positive fraction of $K$.

For $K+4+U\le d\le2K+3$ write $d=K+3+u$. In the base chain pair weights contribute at most $K-u+2$ to $W_d$ and triples at most $u$ by the calculation in Section 2, which applies on the base graph for all $1\le u\le K$. Indeed each stationary arc has mass $1/m$ and a specified successor costs $1/b_y$. Hence $W_d\le K+2$. Throughout the entire intermediate range we may now use $W_d\le(1-\xi)(d-1)$ with $\xi=K^{-3/20}/10$ for large $K$.

**Transferring the slack to tours.** In a single circuit, discard runs that use any vertex of degree below $B_0=\lfloor K^{3/8}\rfloor$. At most $q(B_0^2+B_0)=o(\xi K)$ starts are lost because the low-degree vertices collectively occur at most $B_0^2+B_0$ times. If there are more than $d-1$ hits, at least $(1-\xi/4)(d-1)$ high-degree hits remain for large $K$.

Represent a run of $\ell$ letters by its $\ell$ consecutive arcs whose tails are the letters, including the exit after the last letter. For $r=\lceil K^{1/6}\rceil$, any violating tour contains at least

$$
 \big((1-\xi/2)(d-1)\big)^r
$$

ordered $r$-tuples of such high-degree hits with disjoint arc sets. In fact after each selection at most $2q$ starts are forbidden by overlap on the circle, and $2qr=o(\xi K)$. A start has at most one successful length.

Count these tuples in the unconditioned bijection model, requiring distinct arcs throughout. A prescribed tuple specifies $a_i$ input-output assignments at vertex $i$, with $\sum a_i\le rq$. If consistent its probability is $\prod 1/(b_i)_{a_i}$, bounded above by

$$
 \exp(O((rq)^2/B_0))\prod b_i^{-a_i}=(1+o(1))\prod b_i^{-a_i}.
$$

Only high-degree vertices carry assignments. Group the tuples by their vertex sequences, including the final exit destinations. For each collection of sequences using arc type $(i,j)$ a total of $l_{ij}$ times, the number of assignments of distinct arc labels is $\prod(A_{ij})_{l_{ij}}$. Averaging over the random squares **without conditioning on regularity**, its expectation is at most $\exp(O((rq)^2/b^2))=1+o(1)$ by Section 1 and independence (fixed cells give at most one). All possible vertex sequences follow base arcs. The resulting product $\prod b_i^{-a_i}$ is exactly the product of the base Markov path weights with initial arcs under counting measure, because a stationary initial arc has mass $1/m$ and each specified successor contributes $1/b_i$. Dropping the distinctness and high-degree restrictions in that weighted sum bounds the expectation by $(1+o(1))W_d^r$. Markov's inequality now bounds the probability of a single circuit violating this distance by

$$
 (1+o(1))\left(\frac{1-\xi}{1-\xi/2}\right)^r.
$$

Here $rq=O(K^{1/6}(\log K)^2)$, so $(rq)^2/B_0=o(1)$ and $(rq)^2/b^2=o(1)$. Since $r\xi/\log K\to\infty$, even summed over the indicated distances this is $o(K^{-2})$ before conditioning. The use of disjoint paths avoids any independence assumption for overlapping runs.

## 4. Long sums via random exit lists

Here fix any regular graph. We need only linear counts. Independently permute the outgoing lists at all vertices, placing the loop at $K$ first in its list, and walk from $K$ using the next unused exit until stuck. Conditional on using all arcs the tour is uniform with the specified first arc, since each successful list system gives one tour and conversely. There are $\prod b_i!/K$ list systems. The success probability is therefore $K$ times the single-circuit probability above.

Read the successive letters starting at $K$ and omit the final return after $m$ arcs. For any fixed $d>20K(\log K)^2$, at each new letter the indicator of creating a pair of partial sums at distance $d$ has conditional mean at most $2\lceil\log K\rceil/s$ if the current vertex has $s$ unused exits. Indeed, as in Section 3, at most two previous partial sums could work, and no destination has multiplicity above $\lceil\log K\rceil$. The initial and forced second letters contribute no hit for such $d$. Stop at failure and pad the indicators by zeros. The sum of predictable means is bounded deterministically by

$$
 2\lceil\log K\rceil\sum_i \sum_{s=1}^{b_i}1/s\le 2\lceil\log K\rceil(K+1)(1+\log K).
$$

By the exponential supermartingale in the companion with $\lambda=1$, the probability of at least $d$ hits is at most $\exp(-d+(e-1)2\lceil\log K\rceil(K+1)(1+\log K))$. Sum over $d\le D=O(K^3)$ and divide by the success probability. The resulting conditional failure probability is $o(1)$.

## 5. Count

In the joint graph and bijection experiment the probability of a regular graph and a single tour is $\Omega(1/m)$. Short and intermediate failures on single tours together cost $o(1/m)$ in this experiment. Long failures cost a vanishing fraction of regular single tours by Section 4, uniformly for each regular graph. Thus the probability of a successful word attaining $D$ is $\Omega(1/m)$.

Every possible rooted word from a single tour has exactly the same unconditional mass. Indeed the parallel-label factor cancels the factorial denominators in the square probabilities. The mass is

$$
 \left(\frac{(b!)^{2b}}{(b^2)!}\right)^p \frac{1}{t!\prod_{i=1}^K i!}.
$$

At most two words represent one translation-reflection class. Taking logarithms yields

$$
 \log E(n)\ge \sum_{i=1}^K\log(i!)+\log(t!)+p\big(\log((b^2)!)-2b\log(b!)\big)-O(\log m).
$$

Stirling's formula gives $\sum_{i=1}^K\log(i!)=\tfrac12K^2\log K-\tfrac34K^2+O(K\log K)$ and $\log((b^2)!)-2b\log(b!)=b^2+O(b\log b)$. As $pb^2=m-o(m)$ the square term supplies the additional $m+o(m)$ needed. More precisely the deficit is $O(K(U+b+1)+K^2\log b/b+K\log K)=O(K^{37/20})$.

For the matching upper bound, all distances through $K+1$ are saturated by single gaps in every minimizing word. Thus adjacent letters satisfy $i+j\ge K$. There are at most $i+2$ choices after letter $i$. Choose the first letter uniformly, then each allowed successor uniformly, using the alphabet $[1,K+1]$. Every minimizing word has probability at least

$
 (K+1)^{-1}(K+3)^{-t}\prod_{i=1}^K (i+2)^{-i}.
$

Summing gives $\log E(n)\le m(\log K-1/2)+O(K\log K)$ by summation of $i\log i$. This proves the claimed error since $\log K=\tfrac12\log(2m)+O(1/K)$. $\square$

## 6. A growing window in total variation

The error term yields more than the fixed-window limit. Use the stationary continuous chain $(Y_j)$ of Theorem 2. Choose a uniform minimizing class with any fixed orientation rule, and write its letters as $X_j$ (gap minus one). Independently choose a uniform start $I$ in $[1,m-r+1]$.

**Theorem 4.** For $1\le r=o(m^{3/40})$, the total variation distance between the following two laws tends to zero.

* $(I,X_I,\ldots,X_{I+r-1})$,
* $(I,\lceil(K+1)Y_1\rceil,\ldots,\lceil(K+1)Y_r\rceil)$ with $I$ independent of the chain.

In fact the same conclusion holds if the prefix ending $\lceil C\log m\rceil$ steps before the window is included on both sides, drawn jointly with $I$ as in the ruler experiment and independently of the comparison chain. Here $C>0$ is any fixed constant. Take an empty prefix when necessary. Thus even the conditional window law given this distant past is close on average.

**Proof.** Denote the word law by $\mu$ and the upper-bound chain from Section 5 by $Q$, with successors uniform on $[\max(1,K-i),K+1]$. The pointwise probability bound and Theorem 3 give the relative entropy estimate

$$
 D_{\mathrm{KL}}(\mu\Vert Q)=\mathbb E_\mu[-\log Q(X)]-\log E(n)=O(m^{37/40}).
$$

Let $e_j$ be the expected relative entropy of the conditional law of letter $j$ given its past against the corresponding transition of $Q$ (initial law at $j=1$). By the chain rule the $e_j$ sum to this bound. Put $s=\lceil C\log m\rceil$. Ignore the first $s+1$ starts at cost $O((s+1)/m)$. For each other start $i$, condition on letters through $i-s$, and compare the following $s+r-1$ steps to a fresh run of $Q$ from the current letter. Their expected conditional relative entropy is $\sum_{j=i-s+1}^{i+r-1}e_j$. Averaging over starts counts each term at most $r+s$ times. Pinsker's inequality, Jensen's inequality and projection to the last $r$ letters bound the average total variation error by

$$
 O\left(\sqrt{(r+s)m^{-3/40}}\right).
$$

For completeness compare this fresh run to the continuous chain. Two steps of $Q$ minorize a common measure of absolute positive mass, by the upper-half argument in Section 2 of the companion. Thus replacing the initial letter by a random one of law $\lceil(K+1)Y_1\rceil$ affects the window by $O(e^{-\gamma s})$. Couple this latter run step by step with the rounded continuous chain. Given $Y=x$ in bin $i=\lceil(K+1)x\rceil$, the next rounded letter is drawn by rounding a uniform point on $[1-x,1]$ upwards to its bin. The discrete transition can likewise be generated from a uniform point on $[(\max(1,K-i)-1)/(K+1),1]$. These intervals are nested, and their lengths differ by at most $3/(K+1)$. The conditional mismatch probability under maximal coupling is at most $\min(1,3/i)$ since the longer interval has length at least $i/(K+1)$. The stationary bin probabilities are $(2i-1)/(K+1)^2$, giving total cost $O((s+r)/K)$ by a union bound up to first mismatch. All errors tend to zero. $\square$
