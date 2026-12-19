# Counting rulers with distance-dependent multiplicities

Research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed.

We study **linear-multiplicity rulers** and both counting questions in Gupta and O'Bryant, [arXiv:2605.14229, Section 7, Problem 5](https://arxiv.org/abs/2605.14229v2). [OEIS A400045](https://oeis.org/A400045) counts the rulers in a fixed interval, including the empty set and singletons. [Theorem 1 in Lean](lean/interval.md) gives a two-term asymptotic for the logarithm of this sequence. [Theorem 3](optimal.md) treats the second question, counting minimum-diameter rulers up to translation and reflection.

For generalized Golomb rulers with superlinear power-law bounds on distance multiplicities, [Theorem 5](superlinear.md) gives an exact minimum diameter for all sufficiently large sizes. Theorem 6 counts the minimizers at full layers with relative error $\exp(-\Omega(K^p))$. The [Lean proof](lean/PowerMarks.lean) covers both statements for point sets. The [versioned Part III](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/a0ee9bd3aae0171cafefb6520221f512df6d483f/superlinear.md) strengthens the error bound in the archived PDF. The [matching lower bound](sharpness.md) is also [proved in Lean](lean/SharpRejection.lean). The fraction of adjacency words rejected by the remaining constraints is $\exp(-\Theta(K^p))$.

[Cite this draft](CITATION.bib) · [Versioned manuscript](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/b520e9a938b5a4c92155d193d1f45a8300ee9457/rulers.pdf)

[Exact minimum diameter and growing windows, Theorems 3–4](optimal.md) · [Superlinear capacities, Theorems 5–6](superlinear.md) · [Lean scope](lean/README.md) · [Earlier PDF](rulers.pdf) · [Finite checks](verify.py) · [Scaling checks](check_scaling.py) · [中文摘要](summary-zh.md)

A [separate note on sublinear multiplicities](sublinear.md) gives an asymptotic diameter argument for $1-10^{-9}\le p<1$. It is outside the PDF. [Lean proves the diameter asymptotic](lean/SublinearAsymptotic.lean) for normalized point sets, including the endpoint $p=1$. The Lean development includes [joint path counts](lean/tour-hits.md) and [an inventory transfer inequality](lean/transfer.md). [Lean now proves the asymptotic count in Theorem 3](lean/PointCount.lean) for normalized point sets modulo reflection, with error at most $120m^{37/40}$. The [proof guide](lean/attainment.md) details the counting argument. The [Lean proof of the moving-window estimate](lean/rounding.md) compares the stationary chains by integrating over whole paths.

The [single-circuit probability note](single-circuit.md) gives an exact recurrence for the randomized threshold graph in Part II. It identifies the maximizing layer and proves a uniform relative error bound of order $\log K/K$. The [Lean proof](lean/PartitionLaw.lean) gives the same probability and error bound for every partition of the arcs into directed rectangles. The note and its [exact checks](check_tree.py) are separate from the PDF.

The [Lean proof for large minimum-diameter LM rulers](lean/attainment.md) covers every distance range and gives a finite lower bound on the number of distinct oriented minimizers. Its explicit size threshold is very conservative. [Williams](https://doi.org/10.5281/zenodo.24362078) treats the diameter question for all sizes.

[Exponential concentration on a single optimal ruler](empirical.md) gives a tail bound for spatial averages of bounded tests of growing windows. For fixed tolerance the exceptional fraction is at most $2\exp(-c m/r)$. The [Lean proof](lean/Exponential.lean) covers arbitrary deterministic orientations and position-dependent tests against the exact rounded forecast.

## Overview

An LM ruler is a set of integers in which distance $d$ occurs at most $d-1$ times. How many rulers are there, and how much freedom remains if the diameter must be as small as possible? We obtain the same entropy per gap, up to a vanishing additive error, for both ensembles at the corresponding size scale. The limiting process is explicit. Given a normalized gap $x$, the next gap is uniform between $1-x$ and $1$. Part II proves a discrete total variation approximation on growing windows even at the minimum diameter.

The main difficulty is that fixing every gap count leaves no spare capacity at small distances. A single prescribed transition graph loses a factor exponential in the number of gaps. We recover this factor by randomizing the interior of the transition matrix in squares with fixed margins. An exact cancellation makes the resulting rooted words equiprobable. Counting disjoint paths before conditioning on a single Euler tour controls the intermediate distances without assuming independence of overlapping runs.

Part III goes beyond the linear case. If $f(d)\sim cd^p$ with $p>1$, then for every sufficiently large size the cheapest gap inventory is exactly attainable. When its last layer is full we obtain a relative enumeration with exponentially small error. The mechanism changes at linear growth. Above it, an explicit scaling of the adjacency matrix gives a strict margin for short sums, and the probability cost of prescribing every letter count is small enough to preserve that margin.

## Statement

Write $R_A(d)=|\{a\in A:a+d\in A\}|$. Let $C_f(n)$ count all subsets $A$ of $\{0,\ldots,n-1\}$ with $R_A(d)\le f(d)$ for every positive integer $d$. Assume that $f$ is nonnegative, integer valued and, for fixed $c,\alpha>0$,

$$
 f(d)=cd+O(d^{1-\alpha}).
$$

We may decrease $\alpha$ to at most one. All logs are natural. Put $K=\lfloor(3n/c)^{1/3}\rfloor$ and $N=cK^2/2$.

**Theorem 1.** [Lean statement](lean/LinearCount.lean) · [Upper bound](lean/interval.md) · [Lower bound](lean/linear-lower.md)

As $n\to\infty$,

$$
 \log C_f(n)=N(\log K-1/2)+o(N).
$$

In particular for $f(d)=d-1$ this gives
$\log C_f(n)=\tfrac12(3n)^{2/3}(\tfrac13\log(3n)-\tfrac12)+o(n^{2/3})$.
This answers the interval-counting part of [Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2) to two orders in the logarithm. Theorem 3 addresses the second part separately. Neither estimate gives relative error $o(1)$ in the count. For related work on minimum diameters see [van Doorn and Gupta](https://arxiv.org/abs/2612.08564).

**Theorem 2.** [Lean probability limits](lean/IntervalProbability.lean) · [Window proof](lean/windows.md) · [Gap count](lean/GapLimit.lean)

Choose a set uniformly from those counted. With probability tending to one the number of gaps between successive marks is $(1+o(1))N$. For each fixed $r$, the empirical distribution of consecutive $r$-tuples of gaps divided by $K$ converges weakly in probability to the stationary Markov law

$$
 \pi(dx)=2x\,dx,\qquad P(x,dy)=\mathbf1_{1-x<y<1}\,dy/x,\quad 0<x\le1.
$$

In particular two successive normalized gaps are asymptotically uniform on the upper triangle of the unit square. For each fixed bounded continuous test function on $[0,\infty)^r$ and fixed positive tolerance the exceptional probability is exponentially small in $N$. Too few gaps to form a window counts as exceptional.

## 1. Near saturation and the upper bound

The empty set contributes one and can be discarded. Suppose there are $m$ gaps, and $a_i$ of them have length $i$. Each $a_i\le f(i)$. The diameter $D=\sum i a_i$ is at most $n-1$. Subtracting the unused short-gap capacity gives

$$
 B=\sum_{i\le K}(K-i)(f(i)-a_i)+\sum_{i>K}(i-K)a_i
 =D-Km+\sum_{i\le K}(K-i)f(i)
 \le K(N-m)+O(K^{3-\alpha}).
$$

Here $n=cK^3/3+O(K^2)$. Thus $m\le N+O(K^{2-\alpha})$. Words with $m<(1-1/\sqrt{\log K})N$ contribute negligibly even counting all $\binom n{m+1}$ sets, by $\binom ns\le(en/s)^s$ and monotonicity up to $n/2$.

For all other words $B=o(K^3)$ uniformly. Hence

$$
 \sum_{i\le K}(f(i)-a_i)+\sum_{i>K}a_i=o(N).
$$

Indeed for fixed $0<\epsilon<1/2$, outside $|i-K|\le\epsilon K$ use $B/(\epsilon K)$ and inside use $O(\epsilon K^2+K)$ by capacity, then send $\epsilon$ to zero. Also $\sum_{i>K} i a_i=o(K^3)$. The number of consecutive pairs summing to at most $K$ is at most $\sum_{i\le K}(f(i)-a_i)$, since a two-gap occurrence is a distinct pair of marks from every one-gap occurrence.

Call a transition $i\to j$ good when both lengths are at most $K$ and $i+j>K$. All but $o(N)$ transitions are good. Uniformly for the words under consideration,

$$
 \sum_{\mathrm{good}}\log(i/K)=-N/2+o(N). \tag{1}
$$

To see this, replace the source counts by $f(i)$ on $[1,K]$. For $i\ge\epsilon K$ the error is $o(N)$ for fixed $\epsilon$, and for smaller $i$ the absolute contribution is $O(K^2\epsilon^2(1+|\log\epsilon|))+o(K^2)$ since $f(i)=O(i)$. The error from replacing $f(i)$ by $ci$ is $O(K^{2-\alpha}\log K)=o(N)$. The full sum follows by $\int_0^1 x\log x\,dx=-1/4$.

For fixed $0<\rho<1/2$ define a probability law $Q_\rho$ on words of length $m$. Start from the geometric distribution $q(j)=K^{-1}(1-1/K)^{j-1}$, $j\ge1$. At each step reset to $q$ with probability $\rho$. Otherwise from $i\le K$ choose uniformly among $K+1-i,\ldots,K$, and from $i>K$ choose uniformly on $[1,K]$ (integer intervals throughout). Charge a good transition at most $\log i-\log(1-\rho)$ in negative log probability. For the initial gap and bad transitions the charge is at most $\log K+\log(1/\rho)+2j/K$ for destination $j$. Their total destination length is $o(K^3)$ by the tail bound above. By (1),

$$
 -\log Q_\rho(w)\le N(\log K-1/2)+2\rho N+o(N). \tag{2}
$$

Here the positive excess of $m$ over $N$ times $\log K$ is $o(N)$. Summing word probabilities gives the desired upper bound after allowing at most $n$ choices each for starting mark and gap count, and sending $\rho$ to zero.

## 2. A chain with slack

Let $L=\lceil K^{2/3}\rceil$, $\delta=K^{-\min(\alpha/4,1/10)}$ and $m=\lfloor(1-\delta)N\rfloor$. On $[L,K]$ take the stationary chain with transitions uniform over $j$ satisfying $i+j>K$. Its degree, stationary mass and normalizer are

$$
 b_i=\min(i,K-L+1),\qquad \pi_i=b_i/Z,\qquad Z=\sum_{i=L}^K b_i=K^2/2+O(KL).
$$

Symmetry of the allowed pairs proves stationarity. Write the gap word as $X_1,\ldots,X_m$, its partial sums as $S_t$, and $S_0=0$. Every two consecutive gaps have sum greater than $K$.

We give details of the concentration estimates used below. For either this chain or the same chain on $[1,K]$, from any state the next state is at least $\lceil K/2\rceil$ with probability at least $1/2$. From there every integer strictly above $K/2$ has probability at least $1/K$. Thus the two-step kernel dominates a common probability measure times an absolute constant. The same holds for $Q_\rho$ (two nonreset steps suffice), uniformly in $\rho<1/2$. Coupling every two steps therefore gives total variation mixing $O(e^{-\gamma t})$ with absolute $\gamma>0$.

Two consequences will be useful.

* For any fixed window length $r$, sums of bounded window functions $|F|\le H$ over $m$ steps deviate from their means by $u$ with probability at most $2\exp(-c_r u^2/(mH^2))$. Indeed in the Doob martingale exposing states, changing the exposed state affects at most $r$ overlapping terms directly. Couple the two future chains at two-step boundaries and use identical subsequent draws. The expected number of additional affected windows is bounded by the geometric coupling time plus $r$. Thus each increment is bounded by a constant times $H$ and Azuma's inequality applies.
* For stationary windows of length at most three with values in $[0,1]$, split starts into $J=\lceil C\log K\rceil$ residue classes. Within each class the joint law differs from independent copies by at most $O(m e^{-\gamma(J-3)})$ in total variation, by successively coupling each next window conditional on the previous ones. Choose $C$ so the total error over all classes and $O(K)$ functions is $o(1)$. If the sum of the means is at most $B_0$, where $B_0\ge L$, the probability of exceeding $(1+\delta/4)B_0$ is, apart from this coupling error, at most $J\exp(-c'\delta^2 B_0/J)$. Indeed each class has mean at most $B_0/J+1$, and Bernstein's inequality with excess $\delta B_0/(4J)$ gives the claim (use the actual class means). The bound is summable over $O(K)$ tests. A fixed positive constant multiple of $L$ in place of $L$ works as well.

By direct summation $\mathbb E X_1=2K/3+O(L+1)$, so the first estimate yields $S_m<n$ with probability tending to one. Also $\mathbb E\log(b_{X_1}/K)=-1/2+o(1)$ by the same integral as (1). Applying the first estimate with $H=\log K$ and $u=m/\log K$ shows that with high probability

$$
 -\log\Pr(X_1,\ldots,X_m)=-\log\pi_{X_1}+\sum_{t<m}\log b_{X_t}
 =N(\log K-1/2)+o(N), \tag{3}
$$

where the probability denotes the mass of the realized word and $\delta\log K=o(1)$.

## 3. All distance constraints at once

We show that with probability tending to one the partial sums form an admissible set.

**Up to $K$.** Only individual gaps can contribute. Below $L$ the counts vanish. For $L\le d\le K$ the expected count is $m b_d/Z\le(1-\delta+o(\delta))cd$. Uniformly in this range and above, $f(d)=cd(1+o(\delta))$. The stationary-window estimate with $B_0=(1-\delta/2)cd$ proves the claim here.

**Between $K$ and $2K$.** Only runs of two or three gaps contribute, since four gaps sum to more than $2K$. Put $d=K+u$, $1\le u\le K$. The probability of a particular allowed pair is $1/Z$, and that of an allowed triple $(x,y,z)$ is $1/(Z b_y)$. There are at most $K-u+1$ pairs. For a triple of sum $d$ the restrictions $x+y,y+z>K$ give $x,z<u$. For each fixed $x<u$, dropping all restrictions except $K+1-x\le y\le K$ leaves at most one $z$ per $y$. Since $1/b_y\le (1+O(L/K))/y$ on the state space, the total triple probability is at most

$$
 \frac{1+O(L/K)}{Z}\sum_{x=1}^{u-1} h_x,
 \qquad h_x=\sum_{y=K+1-x}^{K}1/y.
$$

The $h_x$ increase and their sum over $1\le x\le K$ is $K$ by reversing summation. Thus the partial sum is at most $u-1$. The combined pair and triple probability is at most $(1+O(L/K))K/Z$. At a given start the two events are mutually exclusive. Extend the stationary sequence by two gaps to upper bound the count using $m$ complete windows. Its mean is at most $(1-\delta+o(\delta))cK$. The second concentration estimate with $B_0=(1-\delta/2)cK$ handles all these distances.

**Above $2K$.** Fix $d>2K$. On revealing $X_t$, let $I_t$ indicate that $S_t-S_s=d$ for some $0\le s<t$. Given the past, a candidate $S_s$ must lie in

$$
 [S_{t-1}+L-d,S_{t-1}+K-d].
$$

Three previous marks cannot fit there, as two successive gaps sum to more than $K$. Each candidate specifies one possible next gap. Thus $I_1=0$ and its predictable probabilities $p_t$ satisfy $p_t\le 2/b_{X_{t-1}}$ for $t\ge2$. This bound is common to every $d$.

Now $\mathbb E\sum_{t<m} 2/b_{X_t}=2(m-1)(K-L+1)/Z\le (1-\delta+o(\delta))2cK$. Apply the first concentration estimate with $H=2/L$ and excess $c\delta K/2$. Its exponent is of order at least $\delta^2 L^2$, so with high probability all predictable totals are at most $v=(1-\delta/2)2cK$. For each fixed $d$,

$$
 \Pr\left(\sum I_t\ge(1+\delta/4)v,\ \sum p_t\le v\right)
 \le \exp(-\Omega(\delta^2 v)).
$$

Indeed $\exp(\lambda\sum I_t-(e^\lambda-1)\sum p_t)$ has expectation at most one by iterated conditioning, and we take $\lambda=\log(1+\delta/4)$. Union bound over $d<n$ suffices since $S_m<n$ with high probability. The threshold is below $f(d)$ throughout this range.

Combining these estimates with (3), a set of words of probability $1-o(1)$ consists of valid words each of mass at most $\exp(-N(\log K-1/2)+o(N))$, with deterministic uniform error from the indicated concentration thresholds. Distinct words give distinct sets starting at zero. This proves the lower bound and Theorem 1.

## 4. Local law

Fix a bounded continuous function $F$ of $r$ normalized gaps and a positive tolerance $\varepsilon$. For the untruncated chain on $[1,K]$ the stationary probabilities are $2i/(K(K+1))$. Its stationary normalized $r$-windows converge in law to the process in Theorem 2. Indeed the initial distribution converges by Riemann sums, and one can couple by inverse distribution functions, then iterate the update $i\mapsto K-i+\lceil Ui\rceil$ with fresh uniform $U$ in $(0,1)$. The scaled update differs from $x\mapsto 1-x+Ux$ by at most $1/K$. Bounded convergence gives convergence of expectations. This also verifies stationarity of the limit.

Couple $Q_\rho$ with this stationary chain. In a stretch of $s$ steps with no reset, even if the starting value exceeds $K$, one step brings the process into $[1,K]$ and the remaining steps mix exponentially. For windows starting after step $s+1$, their expectations differ from the untruncated stationary expectations by at most

$$
 2\|F\|_\infty\big((s+r)\rho+O(e^{-\gamma(s-1)})\big).
$$

Choose $s$ large, then $\rho$ small, so the average expectation is within $\varepsilon/2$ of the limit for large $K$ and all the near-saturated lengths. By the first concentration estimate, the $Q_\rho$ probability of deviation from the limit by at least $\varepsilon$ is at most $\exp(-aN)$ with $a>0$ independent of sufficiently small $\rho$. Taking $2\rho<a/2$ in (2), the number of exceptional words, including possible translations and lengths, is bounded by $\exp(N(\log K-1/2)-aN/2+o(N))$. The short lengths discarded in Section 1 are smaller still. Divide by Theorem 1. This proves the test-function assertion and hence the stated weak convergence in probability (use a countable convergence-determining family). The claim about gap count follows from Section 1. $\square$
