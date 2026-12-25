# Relative enumeration by truncating the distance constraints

[Exact recurrence](exact-transfer.md) · [Lean formulas](../../lean/Counting/Relative/Transfer.lean) · [State bound](../../lean/Counting/Relative/StateBudget.lean)

A linear-multiplicity ruler has fewer than $d$ pairs at each positive integer distance $d$. How far must a counting algorithm look to recover almost all of the constraints' effect? For both counts (fixing the number of marks in the second) in [Problem 5](https://arxiv.org/abs/2605.14229v2), a distance horizon of order $K^2/\log K$ suffices. Here $K$ is of the order of the square root of the typical number of marks. The approximants below are finite recurrences. The shorter recurrence gives a smaller state bound of $\exp(O(K^2/\log K))$ for interval and unrestricted-size counts. For minimizers of a prescribed size $n$, the [joint sieve](#a-sieve-for-joint-distance-violations) reduces the state bound to $\exp(O(\sqrt n\log n))$.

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

## Fixed diameter with any number of marks

Problem 5 asks how many rulers have diameter exactly $L(n)$ up to translation and reflection. One can also read this as allowing **any** number of marks. For instance $L(4)=8$. At that span there are two classes of four-mark rulers and six classes in total.

Let $U(S)$ count all nonempty LM rulers of diameter $S$ modulo translation and reflection. Keep $m,K,t,S$ as in the minimum-diameter formula. The following identity holds at the specified greedy span even without an attainment assumption. Write $N(r,S)$ for the exact oriented count and $P(r,S)$ for the number of its palindromic gap words. Then

$$
 2U(S)=\sum_{r=0}^m \big(N(r,S)+P(r,S)\big).
$$

Indeed, $r>m$ gaps would cost at least $S+(r-m)(K+2)$ by the greedy lower bound. Each reflection class of size two contributes two words. Each singleton contributes one word and one palindrome. Distinct gap counts give disjoint classes.

The same identity holds with $S=L(n)$ and $m=n-1$ for **every** $n\ge1$, including when the greedy bound is strict. Compute $L(n)$ by the [bounded search](../../lean/Counting/Exact/FirstSpan.lean). Removing the leftmost mark of a minimizer with $n+1$ marks preserves every multiplicity bound and decreases its span by at least two, since distance one is forbidden. Translate the remaining marks to start at zero. Thus $L(n+1)\ge L(n)+2$, and no larger size occurs at span $L(n)$. The [all-size formula](../../lean/Counting/Relative/FirstSpanOrbits.lean) follows by summing the orbit counts through $m$.

For all sufficiently large $K$, uniformly for $0\le t\le K$, we have $S=L(m+1)$ and

$$
 \left|\frac{\sum_{r=0}^m T_H(r,S)}{2U(S)}-1\right|
 \le \exp(-K^2/8).
$$

**Proof.** The truncation can overcount and omission of the palindrome correction can undercount. For each $r\le m$, the earlier violation bound gives

$$
 0\le T_H(r,S)-N(r,S)\le \exp(L-K^2/4).
$$

Here $L=(K^2/2)(\log K-1)$ denotes the logarithmic lower bound used above. To bound $P(r,S)$, retain the first $\lceil r/2\rceil$ gaps. For fixed $r$ they determine a palindrome uniquely. The points formed by those gaps starting at zero lie in $[0,S]$ and number at most $B=m/2+2$. For $d=1$ each such point set has weight at least $\exp(-B(1+\log K))$. The weight sum thus gives

$$
 P(r,S)\le\exp\big((S+1)/K+B(1+\log K)\big)
 \le\exp(L-K^2/4).
$$

The last step uses $B\le K^2/3$, $S+1\le K^3/2$ and $\log K\ge20$ eventually. Both nonnegative corrections are bounded separately by $(m+1)\exp(L-K^2/4)$. The absolute value of their difference satisfies the same bound. Now $2U(S)\ge N(m,S)\ge\exp L$ and $m+1\le\exp(K^2/8)$ eventually. This proves the claim.

Lean verifies the [palindrome bound](../../lean/Counting/Relative/MirrorHalf.lean), the [finite identity and size restriction](../../lean/Counting/Relative/AllSizes.lean), the [error comparison](../../lean/Counting/Relative/AllRate.lean) and the [point-set statement](../../lean/Counting/Relative/SpanOrbits.lean) at the greedy span. The identification with the minimum span for large sizes uses the same attainment result as above.

## Size of the computation

Cache only states passing the capacity test. The frontier is a subset of $[0,H]$, and each of the $H+1$ counters including the dummy zero coordinate takes values in $[0,H]$. The [formal bound](../../lean/Counting/Relative/StateBudget.lean) on these states is

$$
 2^{H+1}(H+1)^{H+1}\le \exp(9K^2).
$$

Indeed $(H+1)\log K\le 3K^2$ and $H+1\le K^2$ eventually. The remaining gap count and span add at most $(N+1)^2$ choices. Each entry tries at most $N$ gaps. A table indexed by the bit mask and base-$(H+1)$ counter vector therefore uses $\exp(O(K^2))$ arithmetic operations. Entries count compositions of span at most $N$, so $O(N+1)$ bits suffice per entry. This implementation analysis follows from the state bound. Lean checks the recurrence, its interpretation, the error and the state bound. It does not verify a specific cache implementation or machine runtime.

The true counts grow as $\exp(\Theta(K^2\log K))$. The saving over listing every ruler is asymptotic. The proof gives very conservative thresholds, and a simple closed asymptotic expression independent of this growing recurrence remains unknown here.

## A subexponential recurrence for a fixed number of marks

For the minimum-diameter count with $n=m+1$ marks, we can reduce the state bound from exponential to subexponential in $n$. This trades some accuracy for a smaller table. Put

$$
 R=K^{37/20},\qquad J=\left\lceil 120R/\log K\right\rceil.
$$

**Theorem.** For $K\ge30$, $\log K\ge 12000000$ and every $0\le t\le K$,

$$
 1\le \frac{T_J(m,S)}{2E(m+1)}\le 1+\exp(-10R),
 \qquad 2^{J+1}(J+1)^{J+1}\le \exp(366R).
$$

In particular the table has $\exp(O(n^{37/40}))$ entries including the polynomial factors for gaps and span. The [Lean theorem](../../lean/Counting/Relative/ShorterOptimal.lean) also gives the ratio limit and, for each $\varepsilon>0$, the eventual bound $\exp(\varepsilon m)$ on the number of frontier and counter states. The threshold inherited from the entropy argument precludes reading this as a practical accuracy guarantee for small inputs.

**Why the shortest span matters.** Take any horizon $h\ge K+1$. At span $S$ with $m$ gaps, the truncated constraints still force the cheapest gap multiset $G$. It contains $i$ copies of $i+1$ for $1\le i\le K$ and $t$ copies of $K+2$. Indeed, relaxing capacities above $h$ to $m$ leaves the greedy lower bound and its equality case unchanged. Distances through $K+1$ are saturated by single gaps. Thus [each adjacent pair of gaps sums to at least $K+2$](../../lean/Counting/Relative/TiltInventory.lean).

**An inventory window for the same count.** For $H\ge K+1$ set $T=K+2$ and $q=\max(1,\lfloor H/T\rfloor)$. Run the [window recursion](../../lean/Counting/Complements/SignedWindow.lean) on $G$, with bandwidth $\max(0,H-T)$, checking only counters at distances $T\le d\le H$. The preceding argument proves necessity. Conversely an admissible ordering of $G$ has the required span and satisfies all capacities below $T$, because every segment of two or more gaps sums to at least $T$. Passing the remaining tests therefore suffices. This proves [exact equality](../../lean/Counting/Complements/SignedOptimal.lean) with $T_H(m,S)$, including the empty test at $H=K+1$. At $H=J$ the same ratio limit follows.

The window has at most $(K+3)^{2q}$ encodings by padding with zeros. For the remaining inventory there are at most $(K+2)^{K+1}$ choices when $t\le K$. Together these require $O(K\log K+J\log K/K)$ bits at $H=J$. Each distance counter is at most $m$, since a positive segment of a given sum has at most one end per start. The counters still cost $O(J\log K)$ bits. Thus memoization gives the same overall exponential order of the state bound. This window does not extend the signed compression to large bandwidths.

**At most two choices.** Generate a word from right to left. Let $g$ be the existing suffix and $y$ its first gap, taking $y=K+2$ if empty. Allow $2\le x\le K+2$ with $x+y\ge K+2$ as the next gap. There are at most $y+1$ choices. Fix any distance $d$. Prepending $x$ creates a new pair at $d$ exactly when $d-x$ is a point of the suffix measured from its left endpoint. The candidate offsets lie in an interval of length $K$. Any three suffix marks span at least $K+2$, so [at most two choices](../../lean/Counting/Relative/TwoChoices.lean) can contribute. This holds after every history, including histories with overlapping pairs.

**Weighted count.** For $u\ge0$ let $p(y)=y+1+2e^u$ and $P(g)=\prod_{a\in g}p(a)$ with multiplicities. Write $r_d(g)$ for the number of occurrences of $d$ among the segment sums. Give $g$ weight

$$
 W_d(g)=\frac{p(y)\exp(u r_d(g))}{P(g)}.
$$

For each allowed $x$ the ratio $W_d(xg)/W_d(g)$ is $1/p(y)$ or $e^u/p(y)$. By the two-choice bound their sum is at most one. Starting with the empty word, the [total weight at depth $m$](../../lean/Counting/Relative/TiltTree.lean) is at most $p(K+2)$. Each excess word has some $h<d\le m$ with $r_d(g)\ge d$, since each starting mark contributes at most once. It has $P(g)=P(G)$ and contributes weight at least $e^{uh}/P(G)$ for that $d$. Summing over $0\le d\le m$ gives the [finite estimate](../../lean/Counting/Relative/TiltTail.lean)

$$
 0\le T_h(m,S)-N(m,S)\le(m+1)p(K+2)P(G)e^{-uh}.
$$

**Comparison with the entropy bound.** Put $Q=(K+1)\prod_{a\in G}(a+1)$. Each distinct gap $a$ occurs at most $a$ times, so its contribution to $\log P(G)-\sum_{a\in G}\log(a+1)$ is at most $2e^u$. Including the initial factor gives the [price estimate](../../lean/Counting/Relative/TiltPrice.lean)

$$
 \log(p(K+2)P(G))\le \log Q+2+2(K+3)e^u.
$$

The [entropy estimate](../../lean/Counting/Optimal/EntropyGap.lean) and the two orientations of each genuine minimizer give $\log Q-\log N(m,S)\le40R$. Take $u=(\log K)/2$. The [scale inequalities](../../lean/Counting/Relative/TiltScale.lean) give $J\ge K+1$, $Ju\ge60R$ and

$$
 \log(m+1)+2+2(K+3)\sqrt K\le10R.
$$

The relative excess is at most $\exp((40+10-60)R)$. Finally $(J+1)\log K\le122R$ and $J+1\le K^2$, giving the stated state bound. The argument requires the full cheapest inventory. We do not use this smaller horizon for the interval or unrestricted-size counts.

## A sieve for joint distance violations

**Theorem.** Let $n=m+1$, $m=K(K+1)/2+t$, $0\le t\le K$, and use the minimum span $S$ above. For $K\ge128$ and $\log K\ge12000000$ the integer $Z$ defined below satisfies

$$
 \left|\frac{Z}{2E(n)}-1\right|\le \exp(-10K^{37/20}).
$$

The recurrence uses at most $65K$ distance counters per subproblem. With memoization, all subproblems together take $\exp(O(K\log K))=\exp(O(\sqrt n\log n))$ bit operations and space. The estimate is uniform in the last layer $t$. It concerns the count with a prescribed number of marks. The large threshold comes from the lower bound for $E(n)$.

**Construction.** Let $A$ be the oriented gap words at $(m,S)$ satisfying all restrictions through $64K$. They have inventory $G$ and adjacent sums at least $K+2$ by the shortest-span argument. Write $F=[64K+1,m]\cap\mathbb{Z}$ and let $A_D$ be the words in $A$ with $r_d\ge d$ for every $d\in D$. Other distances in $F$ are unrestricted. Set

$$
 Z=\sum_{j=0}^{K-1}\ \sum_{D\subseteq F,\ |D|=j}(-1)^j|A_D|.
$$

A word with no violations contributes one, and distances beyond $m$ cannot violate a capacity. For a word with nonempty violation set $B$, choose one element of $B$ and pair subsets by toggling it. All included terms cancel except subsets of size $K-1$ omitting that element. Inserting the element injects those subsets into the $K$-subsets of $B$. Since the exact oriented count is $N=2E(n)$ here, we have the [sieve bound](../../lean/Counting/Relative/JointSieve.lean)

$$
 |Z-N|\le\sum_{D\subseteq F,\ |D|=K}|A_D|.
$$

**Joint exponential estimate.** Fix a set $D$ of size $K$. Give a hit at $d\in D$ weight $w_d=K/(K+d)$ and put $L(g)=\sum_{d\in D} w_d r_d(g)$. Each word in $A_D$ has $L(g)\ge K^2/2$. Write $b_x=L(xg)-L(g)$ for the load of the new prefixes at an allowed step. Two different bounds are needed. For fixed $d$ at most two choices of $x$ can hit $d$, and each hits at most once. Since $w_d\le1/64$,

$$
 \sum_x b_x\le K/32.
$$

For fixed $x$ many distances may be hit together. Pair consecutive gaps of $xg$ starting at the left. If a pair has sum $s\ge K$ and starts at offset $a$, put $b=K+a$. Its two prefix endpoints contribute at most

$$
 2K/b\le 4K/(b+K)\le 4\log((b+s)/b).
$$

The last inequality follows from $\log z\le z-1$ at $z=b/(b+K)$. Summing telescopes, with at most one unpaired endpoint. Every partial word has span at most $m(K+2)\le K^3$, so [each load](../../lean/Counting/Relative/JointRate.lean) satisfies $b_x\le2+4\log(K+K^3)$.

Set $u=1/(64\log K)$ and $p(y)=y+1+uK/16$. Then $0\le ub_x\le1/2$ because $K+K^3\le K^4$. On this interval $e^z\le1/(1-z)\le1+2z$. With $y$ the first gap of $g$ or $K+2$ at the root, the [row sum](../../lean/Counting/Relative/JointRow.lean) satisfies

$$
 \sum_x e^{ub_x}\le y+1+\sum_x 2u b_x\le p(y).
$$

Use $P(g)=\prod_{a\in g}p(a)$ and assign weight $p(y)e^{uL(g)}/P(g)$ to the node $g$. A child has weight ratio $e^{ub_x}/p(y)$. Induction from the root bounds the sum at depth $m$ by $p(K+2)$. Each word in $A_D$ has the same denominator $P(G)$, so [simultaneous violations](../../lean/Counting/Relative/JointTail.lean) obey

$$
 |A_D|\le p(K+2)P(G)e^{-uK^2/2}.
$$

This argument only uses the row sum and the maximum individual load. It imposes no independence condition on the distances or on successive choices.

**Relative error.** There are at most $(K^2)^K$ sets in the error sum. Apply the preceding price estimate with parameter $\log(uK/32)$ and the same entropy bound $\log Q-\log N\le40R$, where $R=K^{37/20}$. The [finite bound](../../lean/Counting/Relative/JointFinite.lean) gives

$$
 \frac{|Z-N|}{N}\le
 \exp\left(2K\log K+2+(K+3)uK/16+40R-uK^2/2\right).
$$

For clarity, put $x=K^{1/120}$. At the stated threshold $x\ge(\log K)^2$ by the cubic term of the exponential series. Thus $K\log K\le R=x^{222}$ and $54\cdot256\log K\le x^{18}$, giving $54R\le uK^2/4$. Also $(K+3)uK/16\le uK^2/4$. Substitution proves the [claimed error](../../lean/Counting/Relative/JointLimit.lean).

**Evaluating the intersections.** For each $D$ of size below $K$, use the [projected window](../../lean/Counting/Relative/JointWalk.lean) on inventory $G$. Track $[K+2,64K]$ and $D$. Use the ordinary upper bounds on the first set and require at least $d$ hits on each selected distance $d$ at exhaustion. Shorter distances are already correct by adjacency and inventory. Keeping the first $2K$ gaps of the suffix suffices since $64K\le m\le K^2$ and $(K+1)(K+2)>m$. Each transition adds the prefix hits in the tracked coordinates. Projection commutes with addition, proving the recurrence for $|A_D|$. The [integer sum and its limit](../../lean/Counting/Relative/JointTotal.lean) use subsets of each requested size directly.

There are $K+1$ inventory entries, each at most $K+1$. Their sum determines the remaining depth. Pad the window with zeros and bound each counter by $m$, since a fixed start has at most one end for a given distance. The number of possible codes per set is at most

$$
 (K+2)^{K+1}(K+3)^{2K}(m+1)^{65K}.
$$

There are at most $K(K^2)^K$ choices of set, generated by increasing lists of distinct indices. The [total code bound](../../lean/Counting/Relative/JointBudget.lean) is at most $(K+3)^{2(69K+2)}$. The [state invariant and injection](../../lean/Counting/Relative/JointState.lean) give the same bound for the states. Indeed the unused gaps remain a sorted sublist, so multiplicities determine it. Every retained gap is positive, making zero padding unambiguous. Each counter plus the unused length is at most $m$, since each step consumes one gap and adds at most one hit at each distance. Store values by these codes within each set. A transition scans polynomially many gaps and counters, with at most $K+1$ choices. Every continuation count is at most $m!$, and even the sum of absolute terms is bounded by $m! K(K^2)^K$. The resulting bit lengths and the work per code are polynomial in $K$. This proves the complexity assertion. Lean verifies the recurrence, error, limit and bound on the number of states. The memoization and bit-cost analysis are given here in prose.

## A shorter recurrence without a prescribed inventory

The interval and unrestricted-size questions also admit a state bound subexponential in $K^2$. Set

$$
 B=K^2/\log K,\qquad D=\lceil2400B/\log K\rceil,\qquad
 A=(K^2/2)(\log K-1/2).
$$

**Theorem.** With $K=\lfloor(3n)^{1/3}\rfloor$, for all sufficiently large $n$,

$$
 1\le C_D(n)/C(n)\le1+e^{-B}.
$$

With $K,t,m,S$ as in the minimum-diameter formula, for all sufficiently large $K$ uniformly in $0\le t\le K$,

$$
 \left|\frac{\sum_{r=0}^m T_D(r,S)}{2U(S)}-1\right|\le e^{-B}.
$$

Both recurrences use at most $\exp(7206B)$ frontier and counter states, since $(D+1)\log K\le2402B$ and $D+1\le K^2$. This yields $\exp(O(n^{2/3}/\log n))$ table entries for intervals of length $n$ and $\exp(O(n/\log n))$ entries at diameter $L(n)$. See the [state bound](../../lean/Counting/Relative/IntervalDepth.lean), [interval limit](../../lean/Counting/Relative/IntervalTotal.lean) and [unrestricted-size limit](../../lean/Counting/Relative/SpanTotal.lean).

### How many choices can hit one distance?

Consider a suffix $g$ with positive gaps and the LM restrictions through $K$. When we prepend $x$, a new pair at distance $d$ requires a suffix mark at offset $d-x$. For $1\le x\le6K$, the corresponding marks lie in an interval of length $6K$. If $q$ marks are in that interval, the consecutive gaps between them have total length at most $6K$. For any integer $1\le b\le K$,

$$
 bq\le 6K+b+\sum_{i=1}^b i(b-i)\le6K+b+b^3.
$$

Indeed at most $i$ gaps have size $i$, and all other gaps of size at least $b$ incur no deficit. With $b=\lceil K^{1/3}\rceil$ we obtain $q\le16K^{2/3}$. The [formal proof](../../lean/Counting/Relative/TargetBound.lean) uses a [direct induction](../../lean/Counting/Relative/LocalChoices.lean) on the suffix.

### A weighted row with room for hits

Use $\delta=40/\log K$, $\beta=(\log K)/K$ and the [Part I weights](interval-rulers.md#1-upper-bound-for-theorem-1). Write $Y(x)=\min(K,x+\delta K)$, and let $w(x)=\log Y(x)+\delta-\beta x$ for $1\le x\le K$ and zero otherwise. For previous gap $y$ (default $K$) put

$$
 a_y(x)=Y(x)\exp(-\beta x-w(x)-w(x+y)).
$$

For $N\le K^4$, the [row reserve](../../lean/Counting/Relative/RowReserve.lean) is

$$
 \sum_{x=1}^N a_y(x)+1/\beta\le Y(y).
$$

In detail, the ranges through $K-y$ (empty if $y\ge K$), the remaining terms through $K$, and the tail contribute at most $4/\beta$, $\min(y,K)e^{-\delta}$ and $1/\beta$, respectively, by the geometric sums in Part I. [Ready.absorb](../../lean/Counting/Interval/IntervalRows.lean) allows twice the first and third bounds together with the middle one.

Every term is at most one. For $x>6K$ it is at most $K e^{-6\log K}$, so the entire remote sum is at most one. Taking $u=(\log K)/6$, weighting every hit by $e^u$ adds at most

$$
 (16K^{2/3}+1)e^u\le1/\beta
$$

for large $K$. Thus the [weighted row](../../lean/Counting/Relative/IntervalTilt.lean) still sums to at most $Y(y)$ for every admissible history.

### From the row to a relative error

For a suffix $g$ let $s(g)$ be its total length. Use the weight

$$
 Y(y)\exp\left(-\beta s(g)-\sum_{i=1}^K r_i(g)w(i)+u r_d(g)\right).
$$

Prepending $x$ charges at least $w(x)+w(x+y)$, since all prices are nonnegative and the second term vanishes for the empty suffix. Each hit increments $r_d$ by exactly one. The weighted row therefore bounds the sum over children by the parent's weight. Every suffix of a truncated word satisfies the short constraints since $D\ge K$. Applying the prefix tree inequality to reversed words gives total weight at most $K$ at each fixed depth for each $d$.

Take $S'\le N\le K^3/3+4K^2$ and $r+1\le K^4$. A spurious word has a witness $d\le r$ with $r_d>D$. Summing the bound over witnesses gives

$$
 T_D(r,S')-N(r,S')\le(r+1)K\exp\left(\beta N+\sum_{i=1}^K(i-1)w(i)-uD\right).
$$

Here $N(r,S')$ denotes the exact oriented count. At length $\lfloor K^3/3\rfloor$ the Part I cost estimate bounds the first two terms of the exponent by $A+80B+14K(\log K+1)$. Enlarging the length costs at most $5K\log K$. Thus these terms total at most $A+120B$ eventually. Since $uD\ge400B$, the [per-span excess](../../lean/Counting/Relative/ScaleTail.lean) is at most $\exp(A-270B)$ including the prefactor.

For intervals there are at most $n^3$ choices of start, number of gaps and span. This gives excess at most $\exp(A-250B)$. The [lower precision bound](../../lean/Counting/LowerBounds/Precision.lean) with parameter $1/\log K$ gives $\log C(n)\ge A-B$ eventually.

For fixed span $S$, the [oriented minimum count](../../lean/Counting/Relative/SpanLower.lean) gives $2U(S)\ge N(m,S)\ge\exp(A-70B)$. Indeed the log reference denominator differs from the leading term by at most $10K(\log K+1)$, and the entropy loss is at most $40K^{37/20}\le40B$ eventually. Summing the per-span excess over $m+1$ possible gap counts now gives the required upper bound. For the opposite inequality, the palindrome estimate above bounds the entire correction by $\exp(A-K^2/4-K^2/8)$ eventually. This is at most $2U(S)e^{-B}$ for large $K$.

## Adaptive truncation for the interval count

The interval count admits a smaller table if we allow a weaker error bound. Put $\ell=\log K$, $B=K^2/\ell$, $W=B/\ell$, $A=(K^2/2)(\ell-1/2)$ and $b=\pi^2/12$. Define

$$
 R_K=\frac{28\ell^2}{K}+\frac{3}{\ell^2}\left(1+\frac2\ell\right)
 +\frac{\ell}{K}+b+\frac{b}{1-3/\ell}+\frac{32}{\ell},
$$

$$
 E_K(H)=A+(R_K+2/\ell)B-H\ell/6.
$$

Here $R_K$ is the [critical upper rate](../../lean/Counting/Interval/CriticalRate.lean) at parameters $1,0$. It tends to $\pi^2/6$.

**Adaptive interval theorem.** For each integer $H$ starting at $12K$, compute $C_H(n)$ by the truncated transfer. Estimate

$$
 M_n(H)=\log C_H(n)-E_K(H)-2W
$$

to absolute error at most one, and stop at the first $H$ for which the estimate is at least one. Call this horizon $J$. For all sufficiently large $n$ this rule stops and satisfies

$$
 J=o(W),\qquad 1\le\frac{C_J(n)}{C(n)}\le 1+e^{-W}.
$$

The frontier and counter state bound is $\exp(o(B))$ throughout the search. Even counting all horizons separately and including the polynomial factors for length, span and initial position gives $\exp(o(n^{2/3}/\log n))$ table entries. This is a bound on table size. It does not estimate bit complexity. The fixed horizon $D$ above gives the stronger error $e^{-B}$.

The test uses only the truncated count. In particular it does not use a lower bound computed from unknown exact counts. The tolerance permits rational approximations without testing equality of real numbers. The [Lean theorem](../../lean/Counting/Relative/FineBudget.lean) covers the exact margin and any estimates meeting the tolerance. The numerical evaluation of logarithms is outside its scope. All guarantees here are asymptotic. The finite estimates below use $\ell\ge12000000$.

### An upper bound uniform in the horizon

For all sufficiently large $n$ and every $H\ge12K$ we prove

$$
 0\le C_H(n)-C(n)\le \exp E_K(H).
$$

To keep the coefficient of $B$ sharp, take $a=\ell/(4K)$ and $u=\ell/6$. Use the [soft row](../../lean/Counting/Interval/MarkTiltRows.lean) with zero mark parameter and cutoff $6K$. For positive $x$ put

$$
 Y_0(x)=x+e^{-ax}/a,\qquad w_0(x)=\log(1+Y_0(x)e^{-4ax}).
$$

Use $Y(x)=Y_0(x)$ through $6K$ and $Y(x)=6K+1$ beyond. Use $w(x)=w_0(x)$ through $12K$ and zero beyond. For a previous gap $y$ (default $12K$) let $p_y(x)=Y(x)\exp(-4ax-w(x)-w(x+y))$. Through $6K$ the sum is at most $Y(y)$ and each term is at most one. For $x>6K$ each term is at most $7K e^{-6\ell}$. The [remote sum](../../lean/Counting/Relative/FineKernel.lean) through $n\le K^4$ is at most one.

For a fixed distance $d$, write $I_d(x)$ for the indicator that prepending $x$ creates a pair at that distance. The same suffix argument as above gives at most $16K^{2/3}$ hits through $6K$. As $Y(y)\ge K/\ell$, the [reserve estimate](../../lean/Counting/Relative/FineReserve.lean) yields

$$
 \sum_{x=1}^n p_y(x)e^{u I_d(x)}
 \le Y(y)+1+(16K^{2/3}+1)e^u
 \le Y(y)e^{1/\ell^2}.
$$

The [row inequality](../../lean/Counting/Relative/FineRow.lean) holds for every legal suffix. In the [prefix tree](../../lean/Counting/Relative/FineCapital.lean) multiply the earlier path weight by $e^{-m/\ell^2}$ at depth $m$, using $4a$ in place of $\beta$ and the new prices through $12K$. The additional factor pays for the row increase at each step. The weight at the root is $6K+1$. Thus with

$$
 P=4an+\sum_{i=1}^{12K}(i-1)w(i)
$$

the [excess at fixed span](../../lean/Counting/Relative/FineTail.lean) is at most $(m+1)(6K+1)\exp(P+m/\ell^2-Hu)$. Every nonempty truncated class has $Km\le n+K^3$ by the gap deficit bound, so $m\le2K^2$ and $m/\ell^2\le2W$. The [depth estimate](../../lean/Counting/Relative/FineDepth.lean) bounds the prefactor by $K^6$. Summing over at most $n^3\le K^{12}$ triples adds at most $18\ell$ to the log bound. Applying the critical cost estimate to the price sum with cutoff $6K$ and retaining the actual span allowance $4an$ gives [the inequality](../../lean/Counting/Relative/FineCost.lean) $P+18\ell\le A+R_K B$. This proves the [uniform upper bound](../../lean/Counting/Relative/FineTotal.lean).

### Why the search stops early

At acceptance $M_n(H)\ge0$. Thus the excess is at most $C_H(n)e^{-2W}$. For $x=e^{-W}\le1/2$, $(1-x^2)^{-1}\le1+x$, giving the [relative estimate](../../lean/Counting/Relative/FineTest.lean).

For every fixed $\varepsilon>0$, eventually $\varepsilon W\ge12K$. Uniformly for $H\ge\varepsilon W$, use $C_H(n)\ge C(n)$ and the [third term](../../lean/Counting/LowerBounds/LayerThird.lean) $\log C(n)=A+(\pi^2/6+o(1))B$. Then

$$
 M_n(H)\ge(\pi^2/6-R_K-4/\ell+\varepsilon/6+o(1))B.
$$

This tends to infinity. In particular the [margin is at least two](../../lean/Counting/Relative/FineMargin.lean), forcing acceptance even with the allowed error. The [first accepted horizon](../../lean/Counting/Relative/FineChoose.lean) is at most $\lceil\varepsilon W\rceil$ eventually, proving $J=o(W)$. For $H\le J$ the logarithm of the state budget is $(H+1)\log(2(H+1))\le3(J+1)\ell=o(B)$. No monotonicity of the estimated margins is required.

For completeness, the [cumulative table bound and ratio limit](../../lean/Counting/Relative/FineTables.lean) include all horizons from zero to $J$, even those skipped at the start. With $Q(H)=2^{H+1}(H+1)^{H+1}$, for each $\varepsilon>0$ and all sufficiently large $n$,

$$
 \sum_{H=0}^J (n+1)^3 Q(H)\le K^{14}e^{\varepsilon B/2}\le e^{\varepsilon B}.
$$

Indeed $J+1\le K^2$, $n+1\le K^4$ and $K\ell\le B$ eventually. The three indices allow separate entries for the initial position, remaining gap count and span.

## The generating polynomial by number of marks

Let $\mathcal A_n$ be the LM rulers in $[0,n)$, including the empty set. Write

$$
 Z_n(z)=\sum_{A\in\mathcal A_n} z^{|A|},\quad
 K=\lfloor(3n)^{1/3}\rfloor,\quad q=K^2/2,\quad
 B=K^2/\log K,\quad D=\lceil2400B/\log K\rceil.
$$

In particular $Z_n(1)=C(n)$. Keep only the degrees $j$ with $|j-q|\le D$, using the shorter distance test through $D$ for their coefficients. The resulting polynomial is

$$
 P_n(z)=\mathbf1_{q\le D}+
 \sum_{a=0}^{n-1}\ \sum_{\substack{0\le m<n\\|m+1-q|\le D}}
 \ \sum_{0\le S<n-a}T_D(m,S)z^{m+1}.
$$

The [transfer identity](../../lean/Counting/Relative/ActivityTransfer.lean) groups nonempty sets by start, gap count and span. The exponent is one greater than the gap count. The constant term accounts for the empty set when retained. There are at most $2D+1$ candidate degrees, with the same frontier and counter state bound as above.

**Theorem.** For all sufficiently large $n$, write $z=e^{t+i\theta}$ with $t,\theta$ real and $D|\theta|\le\pi/3$.

* [Zero-free sector](../../lean/Counting/Relative/ActivityExterior.lean). If $t\ge-(\log K)/32$, then $Z_n(z)\ne0$.
* [Uniform relative enumeration](../../lean/Counting/Relative/ActivityLaw.lean). If $|t|\le(\log K)/32$, then
  $|P_n(z)/Z_n(z)-1|\le e^{-80B}$.

Thus the radial interval for approximation runs from $K^{-1/32}$ to $K^{1/32}$, while the angle shrinks with $n$. These are bounds on polynomial values. They give no relative error guarantee for individual coefficients.

### Proof

Put $C=|\mathcal A_n|$ and $L=\log K$. We use three [counting bounds](../../lean/Counting/Relative/ActivityScale.lean). First, $j=|A|\le q+4K\le q+D$ for every true ruler. Second, relaxing the test through $D$ adds at most $Ce^{-240B}$ sets before restricting the degrees. Indeed the bound on the unweighted excess is $\exp(F-250B)$ and $C\ge\exp(F-B)$, where $F=q(\log K-1/2)$. Third, the number of true rulers of size $j$ is at most

$$
 C\exp\big(124B-L(q-j)/4\big).
$$

To see this, the gap count is at most $j$ even for the empty set. Use the [length estimate](interval-rulers.md#6-a-quantitative-law-for-the-entire-gap-histogram) at threshold $j$, with $T/K\ge q-K$ and $KL\le B$.

Multiply both polynomials by $e^{-(t+i\theta)q}$. For $|t|\le L/32$ and a discarded true degree $j$, we have $q-j>D$. Its [total absolute contribution](../../lean/Counting/Relative/ActivityTail.lean) after centering is at most

$$
 C\exp\big(124B-7L(q-j)/32\big)\le Ce^{-396B}.
$$

Here $DL\ge2400B$. Summing over at most $n+1\le e^{4B}$ degrees gives $Ce^{-392B}$. Taking $t=0$ shows that at least half the true rulers are retained.

For retained degrees the centered weight has modulus between $e^{-76B}$ and $e^{76B}$ since $(D+1)L\le2402B$. Its [real part](../../lean/Counting/Relative/ActivityPhase.lean) is at least half its modulus since $|\theta(j-q)|\le\pi/3$. The retained true sum has modulus at least $Ce^{-76B}/4$. Subtracting the bound on the discarded mass leaves at least $Ce^{-76B}/8$ for the full centered polynomial. The additional retained sets from the relaxed test contribute at most $Ce^{-164B}$ in absolute sum. Hence the [relative error](../../lean/Counting/Relative/ActivityError.lean) is bounded by $8e^{76B}(e^{-164B}+e^{-392B})\le e^{-80B}$ for large $n$.

Finally let $t\ge0$ with no upper bound. Each retained centered weight has modulus at least $e^{-tD}$, whereas every discarded true weight has modulus at most $e^{-tD}$. The retained real part is at least $Ce^{-tD}/4$ and fewer than $C/4$ rulers are discarded. The centered sum cannot vanish. Removing the nonzero centering factor proves the claim.

## Arbitrary integer spans

Write $V(S)=\sum_{r=0}^S N(r,S)$ and $P(S)=\sum_{r=0}^S P(r,S)$. The former counts oriented rulers up to translation and the latter counts those fixed by reflection. For every $S\ge1$,

$$
 C(S+1)-2C(S)+C(S-1)=V(S)=2U(S)-P(S).
$$

Indeed $C(n)=1+\sum_{s<n}(n-s)V(s)$. Taking two differences isolates span $S$, and the reflection orbits have size two except at the fixed points. See [the exact identities](../../lean/Counting/Relative/SpanDifference.lean). An estimate of $C(n)$ with small relative error can lose precision upon subtraction. We estimate the span count directly.

For this section choose $K=\lfloor(3S)^{1/3}\rfloor-2$. Use $B,D$ from the preceding section with this $K$ and set $A=(K^2/2)(\log K-1/2)$. Put $q=K(K+1)/2$ and $M=q+3K$. For **every sufficiently large integer** $S$ the [uniform span theorem](../../lean/Counting/Relative/SpanUniform.lean) gives

$$
 \left|\frac{\sum_{r=0}^{M}T_D(r,S)}{2U(S)}-1\right|\le e^{-B}.
$$

To see why no spans are missed, let $G=K(K+1)(K+2)/3$ be the cost of the first $q$ greedy gaps. Expanding $(K+2)^3\le3S<(K+3)^3$ gives, for large $K$,

$$
 G+q+2\le S\le G+3K(K+2),\qquad S\le K^3/3+4K^2.
$$

Every gap after the cheapest $q$ costs at least $K+2$ in the sorted greedy list. Thus no exact word has more than $M$ gaps. Conversely prepend a gap $S-G$ to any exact word with $q$ gaps and span $G$. At distances below this gap there are no new pairs. At or above it there are at most $q+1$ pairs at each distance, strictly fewer than the distance. Deleting the first gap recovers the word. This [injection](../../lean/Counting/Relative/AnyPadding.lean) gives $V(S)\ge N(q,G)\ge\exp(A-70B)$. Since $M+1\le K^2/2+4K$, the [same excess and palindrome bounds](../../lean/Counting/Relative/SpanTotal.lean) apply with $M$ in place of $m$.

## One adaptive horizon for many spans

Use the interval parameters $K=\lfloor(3n)^{1/3}\rfloor$, $\ell=\log K$, $B=K^2/\ell$, $W=B/\ell$ and $A=(K^2/2)(\ell-1/2)$ in this section. Write

$$
 L=\left\lfloor\frac{K^3}{3\ell^6}\right\rfloor,\qquad
 n-\lfloor L/2\rfloor\le S<n.
$$

**Simultaneous span theorem.** Run the [adaptive interval rule](#adaptive-truncation-for-the-interval-count) once at length $n$, obtaining $J$. Read the entries with span $S$ from its last table and form

$$
 V_J(S)=\sum_{m=0}^S T_J(m,S).
$$

For all sufficiently large $n$, simultaneously for every integer $S$ in the displayed range,

$$
 1\le\frac{V_J(S)}{V(S)}\le1+e^{-W/2},\qquad
 \left|\frac{V_J(S)}{2U(S)}-1\right|\le e^{-W/2}.
$$

Moreover for either $X(S)=V(S)$ or $X(S)=U(S)$,

$$
 \log X(S)=A+\left(\frac{\pi^2}{6}+o(1)\right)B
$$

uniformly over the same range. In particular, taking $n=S+1$ gives the [third term for every integer span](../../lean/Counting/Relative/FineSpanThird.lean) as $S\to\infty$. The relative approximations use the interval table budget $\exp(o(B))$ with no new horizons. The expansion for the logarithm alone does not give these relative errors.

### Comparing span and interval counts

We prove the [uniform comparison](../../lean/Counting/Relative/FineCompare.lean)

$$
 V(S)\le C(n)\le V(S)e^{W/2}.
$$

The left inequality uses the translate starting at zero. On the right, put $p=n-L$. Cutting a set at position $p$ gives an admissible set in each piece after translation. The two pieces determine the original set, so [restriction gives](../../lean/Counting/Relative/FineSplit.lean) $C(n)\le C(p)C(L)$. This uses no independence across the cut.

For a nonempty set in the first piece, fix its start, gap count $m$ and span $D<p$. The gap deficit bound gives $Km\le D+K^3$, hence $m\le2K^2$ since $n\le K^3$ eventually. We have $8K^2\le L\le n$ eventually, so $D+m+2\le S$. Prepend a gap $S-D$ as in the preceding padding argument. The map is injective within each triple. Counting the empty set separately and using $V(S)\ge1$ gives [the bound](../../lean/Counting/Relative/FinePad.lean) $C(p)\le(p+1)^3 V(S)$.

For $j=\lfloor(3L)^{1/3}\rfloor\le K/\ell^2$, the two-term interval estimate gives

$$
 \log C(L)\le j^2\ell\le W/\ell\le W/4
$$

eventually. See the [window estimates](../../lean/Counting/Relative/FineWindow.lean). Also $(p+1)^3\le K^{12}\le e^{W/4}$. Multiplying proves the comparison.

### Keeping the relative error after selecting a span

Each truncated word counted in excess at span $S$ contributes to the interval excess at starting point zero. Every other summand of the interval excess is nonnegative. Hence the [slice inequality](../../lean/Counting/Relative/FineSlice.lean) and the interval stopping guarantee give

$$
 0\le V_J(S)-V(S)\le C_J(n)-C(n)\le e^{-W}C(n)\le e^{-W/2}V(S).
$$

This proves the [oriented estimate](../../lean/Counting/Relative/FineDirected.lean) without subtracting three approximations to interval counts.

For reflection, let $k=\lfloor(3S)^{1/3}\rfloor-2$. Since $n\le2S$, eventually $K\le3k$. The mirror fraction bound below gives

$$
 P(S)\le V(S)\exp\left(-\frac{k^2}{4}(\log k-1/2)+k^2\right)\le V(S)e^{-W/2}.
$$

In fact for each fixed $t>0$ the [mirror comparison](../../lean/Counting/Relative/FineSymmetry.lean) gives $P(S)\le V(S)e^{-tB}$ eventually. Use $tB\le K^2\le9k^2$ and $\log k\ge44$. Taking $t=1$ gives the displayed bound. Both $V_J(S)-V(S)$ and $P(S)$ lie in the same interval from zero to $V(S)e^{-W/2}$. Their difference is $V_J(S)-2U(S)$, and $2U(S)\ge V(S)$. This proves the [orbit estimate](../../lean/Counting/Relative/FineOrbits.lean).

Finally $V(S)/2\le U(S)\le V(S)$, so [the two log counts](../../lean/Counting/Relative/FineSpanLog.lean) differ from $\log C(n)$ by at most $W/2+\log 2\le W$ eventually. Divide by $B$ and use $W/B=1/\ell\to0$ together with the interval third term.

### A sharper comparison near the endpoint

For each fixed $\varepsilon>0$, for all sufficiently large $n$ and all spans in the preceding range with $n-S\le\varepsilon W/192$, we have

$$
 V(S)\le C(n)\le V(S)\exp(\varepsilon K/\ell).
$$

In particular $\log C(S+1)-\log V(S)=o(K/\ell)$ with $n=S+1$. This [comparison](../../lean/Counting/Relative/SparseBridge.lean) controls the logarithms. It does not determine an asymptotic equivalent for their underlying counts.

**Proof.** Use the exact stopping test above, so $J+1=o(W)$ and $V_J(S)\le 2V(S)$ eventually. Put $\delta=\varepsilon/96$, $a=n-S+J$ and $p=n-a=S-J$. Then $0<a\le\delta W$ and $2a\le n$ eventually. Every admissible set has at most $K^2/2+4K\le K^2$ marks by the size bound. Put $q=\lfloor n/(2a)\rfloor$ and $b=\lfloor K^2/q\rfloor$. Among the first $q$ disjoint blocks of length $2a$, [one block](../../lean/Counting/Relative/SparsePick.lean) $[t,t+2a)$ contains at most $b$ marks.

Delete its marks and shift every mark at or beyond $t+2a$ left by $a$. The remaining set lies in $[0,p)$. A pair crossing the cut now has distance at least $a+1>J$. Every other pair keeps its distance. Thus for each $d\le J$ the surviving pairs inject into the original pairs at distance $d$, even when pairs on both sides contribute to the same count. This proves [validity for the truncated test](../../lean/Counting/Relative/SparseCut.lean).

Given $t$, move every remaining mark at or beyond $t$ right by $a$. Record the deleted marks in increasing order, padded to length $b$ with the symbol $n$. These data recover the input. Writing $C_J(p)$ for the count with only distances through $J$ tested, we [obtain](../../lean/Counting/Relative/SparseCount.lean)

$$
 C(n)\le n C_J(p)(n+1)^b.
$$

For a nonempty truncated set fix its start, gap count and span $D<p$. Prepend the gap $S-D>J$. This adds no tested distances and is reversible for fixed data. There are at most $p^3$ triples, and the empty set costs one more entry since the single gap $S$ passes the test. Hence [padding](../../lean/Counting/Relative/SparsePad.lean) gives $C_J(p)\le(p+1)^3 V_J(S)$ and therefore $C(n)\le(n+1)^{b+5}V(S)$.

Finally $n<2a(q+1)\le4aq$ and $K^3\le3n$, so [the deletion cost](../../lean/Counting/Relative/SparseParameters.lean) satisfies $bK\le12a$. Thus $b\le12\delta K/\ell^2$. Since $\log(n+1)\le4\ell$ and $40/\varepsilon\le K/\ell^2$ eventually, $(b+5)\log(n+1)\le\varepsilon K/\ell$. Translation to start zero proves the lower bound.

### Local encoding and a wider range of spans

Write $d=n-S$. For each fixed $0<\delta\le1$, eventually for all $1\le d\le\delta n/6$ we have the [one-sided bound](../../lean/Counting/Relative/BlockSlope.lean)

$$
 0\le\log C(n)-\log V(S)
 \le(3/2+2\delta)d\ell/K+5\delta K/\ell.
$$

Consequently both relative estimates of the simultaneous span theorem hold for the [larger range](../../lean/Counting/Relative/BlockRatios.lean)

$$
 1\le n-S\le K^3/(4\ell^3).
$$

The conclusion here concerns the two ratios with $V_J(S)$, with no prescribed number of marks. The table used for them is still the single table at length $n$.

**Proof.** For the comparison only, take the exact stopping distance $H$ for length $S+1$. The endpoint result there gives $V_H(S)\le 2V(S)$. Also $2H\le\delta W$ eventually, uniformly since $S\ge n/2$ and $x/\log x$ increases for $x>e$. More explicitly, for $e\le j\le K$, $\log(K/j)\le K/j-1\le(K/j-1)\log j$. Apply this with $j=\lfloor(3(S+1))^{1/3}\rfloor$. See the [horizon bound](../../lean/Counting/Relative/BlockHorizon.lean).

Use blocks of length $w=d+2H$. Since $W\le n/6$ eventually, $w\le\delta n/3\le\delta n/(2+\delta)$. With $q=\lfloor n/w\rfloor$, the bound $qw>n-w$ gives $n/q\le(1+\delta/2)w$. Some block contains at most $m=\lfloor(K^2/2+4K)/q\rfloor$ marks. By $K^3\le3n$,

$$
 mK\le(3/2+12/K)(1+\delta/2)w\le(3/2+\delta)w
$$

for all sufficiently large $K$ at fixed $\delta$. This is the [density estimate](../../lean/Counting/Relative/BlockDensity.lean).

Delete those marks and shift the right side left by $d+H$, leaving $H$ vacant positions. Again no crossing pair has a tested distance. The remaining interval has length $S-H$, so the same padding argument applies. Given the block location, record the deleted subset of the block. Each possible record has weight at least $K^{-m}$ when a subset of size $i$ gets weight $K^{-i}$. All subsets have total weight $(1+1/K)^w\le e^{w/K}$. Thus the [record count](../../lean/Counting/Relative/BlockEntropy.lean) is at most $\exp(m\ell+w/K)$. Including at most $n$ locations and the padding data gives

$$
 C(n)\le V(S)(n+1)^5\exp(m\ell+w/K).
$$

The [encoding](../../lean/Counting/Relative/BlockCode.lean) uses only one selected block per input. The [polynomial factor](../../lean/Counting/Relative/BlockFactor.lean) includes the factor two from truncation. Eventually $1\le\delta\ell$ and $5\log(n+1)\le20\ell\le\delta K/\ell$. Substitute $w\le d+\delta W$ and use $W\ell/K=K/\ell$ to obtain the claimed [bound](../../lean/Counting/Relative/BlockCost.lean).

Now take $\delta=1/8$. In the larger range $d\le n/48$ eventually and $d\ell/K\le W/4$. The log difference is therefore at most $7W/16+5K/(8\ell)\le W/2$ eventually. Return to the stopping distance $J$ at length $n$. The same slice inequality as before gives $0\le V_J(S)-V(S)\le e^{-W/2}V(S)$. For reflection, $n\le2S$ gives $K\le3j$ eventually by the layer bounds. The previous endpoint mirror bound at $S+1$ gives $P(S)/V(S)\le\exp(-j^2/\log j)$. Since $K^2/\ell\le9j^2/\log j$ and $\ell\ge5$ eventually, this is at most $e^{-W/2}$. Substitution in $2U(S)=V(S)+P(S)$ completes the proof.

## Prescribing both span and number of marks

Retain $K,\ell,A,B,W,L$ and the range $n-\lfloor L/2\rfloor\le S<n$ from the simultaneous span theorem. Write $z=\pi^2/6$. Let $k\ge2$ be the number of marks, $m=k-1$ the number of gaps, and put

$$
 d_k=\frac{K^2/2-k}{W},\qquad I(d)=(\sqrt d-\sqrt z)^2\quad(d\ge0).
$$

Use $I(d)=+\infty$ for $d<0$. Write $V_k(S)=N(m,S)$ and let $U_k(S)$ be the number of reflection classes of these oriented words.

**Joint enumeration theorem.** For the local formula put $I_0(d)=I(\max(d,0))$. Fix any compact $E\subset\mathbb R$. Consider the pairs $(S,k)$ in the specified span range satisfying $d_k\in E$ and $S\ge L(k)$. For sufficiently large $n$ every such pair is attained. When $E\subset(0,\infty)$ the span condition is automatic for large $n$. Uniformly over these pairs, for either $X=V$ or $X=U$,

$$
 \log X_k(S)=A+\big(z-I_0(d_k)+o(1)\big)B,\qquad
 \frac{1}{B}\log\frac{X_k(S)}{X(S)}=-I_0(d_k)+o(1).
$$

There is also a [relative estimate](../../lean/Counting/Relative/FineTiltRatio.lean). Fix $v,\varepsilon>0$. For every integer horizon

$$
 H\ge 6\big(v+\varepsilon\big)W
$$

one has, uniformly for all the above pairs once $n$ is large enough,

$$
 1\le\frac{T_H(m,S)}{V_k(S)}\le1+e^{-vB},\qquad
 \left|\frac{T_H(m,S)}{2U_k(S)}-1\right|\le e^{-vB}.
$$

The horizon is common to all sizes in the stated range. The threshold for $n$ may depend on $E,v,\varepsilon$. This gives a sufficient horizon. No optimality is asserted. The stopping test for the interval total alone need not certify the same relative accuracy for a rare size.

**Conditional large deviations.** Choose uniformly among the $V(S)$ oriented words or among the $U(S)$ classes. Let $D$ be $d_k$ for the sampled size. The laws of $D$ satisfy a large deviation principle at speed $B$ with good rate $I$, uniformly in $S$ and in the choice of law. More explicitly,

- For closed $F$ and $0\le v<w$ with $I(x)\ge w$ on $F$, eventually $\Pr(D\in F)\le e^{-vB}$.
- For open $G$, any $x\in G$ with $x\ge0$ and any $v>I(x)$, eventually $\Pr(D\in G)\ge e^{-vB}$.

Taking $n=S+1$ specializes all three assertions to arbitrary sufficiently large integer spans. The open-set result includes neighborhoods of zero. The local estimates include the boundary subject to the span condition. The large deviation rate on the negative half-line is still infinite.

### Controlling the size after padding

Let $C_j(t)$ count interval sets with exactly $j$ marks in $[0,t)$. Put $p=n-L$, $u=K/\ell^2$ and $b=\lfloor u^2\rfloor$. For the final piece of length $L$, the layer index $j=\lfloor(3L)^{1/3}\rfloor$ satisfies $j\le u$ and tends to infinity. The [mark ceiling](../../lean/Counting/Relative/DistanceCut.lean) gives at most $j^2/2+4j\le u^2$ marks there. Thus $b$ is a valid integer bound.

Start with $k-1+b$ marks in $[0,n)$. Discard the last piece and, if necessary, delete further marks to retain exactly $k-1$ marks in the first piece. Deletion preserves every upper bound on pair counts. The [deletion encoding](../../lean/Counting/Relative/FineTrim.lean) gives

$$
 C_{k-1+b}(n)\le C_{k-1}(p)(n+1)^b.
$$

For $d_k>0$ one has $k-2\le K^2$. Since $L\ge8K^2$ eventually, $p+(k-2)+2\le S$. Fixing the starting point and the original span leaves at most $V_k(S)$ choices by prepending the required long gap. There are at most $p^2$ choices for these two indices. Conversely a word of span $S$ started at zero is an interval set. The [fixed-size comparison](../../lean/Counting/Relative/FineFiber.lean) and the [combined bounds](../../lean/Counting/Relative/FineJointBounds.lean) give

$$
 C_{k-1+b}(n)\le(n+1)^{b+2}V_k(S),\qquad V_k(S)\le C_k(n).
$$

Since $U_k(S)\le V_k(S)\le2U_k(S)$, increasing $b+2$ to $b+3$ suffices for either convention. The [normalized cost](../../lean/Counting/Relative/FineJointCost.lean) is at most $4(b+3)/W=o(1)$ because $\log(n+1)\le4\ell$ and $b/W\le1/\ell^2$.

For a sequence with $d_k\to d>0$, the two interval counts have gap counts $k-2+b$ and $k-1$. Their normalized deficits both converge to $d$. The [interval local theorem](../../lean/Counting/Interval/MarkTiltCount.lean) gives eventual positivity and coefficient $2\sqrt z\sqrt d-d=z-I(d)$ on both sides. Squeezing gives the [joint count](../../lean/Counting/Relative/FineJoint.lean), and subtracting the span expansion gives the [point probability](../../lean/Counting/Relative/FinePoint.lean).

For uniformity, any failure on $E$ yields a subsequence of bad sizes whose deficits converge to some $d\in E$. Extend their gap parameters $k-2$ to the missing indices by $\lfloor K^2/2-dW\rfloor$. The added two marks change the deficit by $2/W\to0$. The [extension argument](../../lean/Counting/Relative/FineSizeCompact.lean) now contradicts the sequence result by continuity of $I$. For compact subsets of the positive half-line this proves [uniformity in size and span](../../lean/Counting/Relative/FineJointUniform.lean).

### The endpoint and a lower bound at every larger span

We first establish a bound with no upper limit on the span. For $r=k-2$ write $r=j(j+1)/2+t$ with $0\le t\le j$, and let $G=j(j+1)(j+2)/3+t(j+2)$. For every sufficiently large $r$ and **all** integers $S\ge L(r+2)$, both conventions satisfy

$$
 X_{r+2}(S)>0,\qquad
 \log X_{r+2}(S)\ge\frac r2(\log(2r)-1)-120r^{37/40}.
$$

Indeed the [minimum-span construction](optimal.md) gives an oriented family of words with $r$ gaps and sum $G$ in which every distance $d\ge j+2$ has at most $d-2$ occurrences. This one unused place per distance is essential. The sorted-gap bound gives $L(r+2)\ge G+j+2$. For any $S\ge G+j+2$, prepend $a=S-G$ to each word. Every new distance is at least $a\ge j+2$, and each is created at most once since the old marks are distinct. This [injection](../../lean/Counting/Relative/EdgePadding.lean) works even for the very next greedy gap. Its image loses at most a factor of two on passing to reflection classes.

In the notation of the entropy estimate for layer $j$, the logarithm of either count is therefore at least $\log Q-40j^{37/20}$, where $Q=(j+1)\left(\prod_{i=1}^j(i+2)^i\right)(j+3)^t$ is the reference denominator for the original inventory. By integral comparison for the sum of $i\log i$ and $0\le i\log(1+2/i)\le2$, the difference between $\log Q$ and $r(\log(2r)-1)/2$ is at most $10j(\log j+1)$ and $j^2\le 2r$. This gives the [displayed bound](../../lean/Counting/Relative/EdgeLower.lean). In particular the [minimum](../../lean/Counting/Relative/EdgeMinimum.lean) equals $G+j+2$ for $j\ge30$ and $\log j\ge12000000$. For $d_k$ in any fixed compact set, $r=K^2/2+O(W)$ uniformly. Thus $j$ tends to infinity uniformly, and the [feasibility test](../../lean/Counting/Relative/EdgeTest.lean) eventually uses just the greedy sum for every requested size. No evaluation of the exact transfer is needed.

Now let $d_k\to0$ along feasible pairs. Then $r\sim K^2/2$ and $\delta=(K^2/2-r)/W=d_k+2/W\to0$. Convexity of $y(\log y-1)/4$, using its tangent at $K^2$ and setting $y=2r$, gives

$$
 \frac r2(\log(2r)-1)\ge A-\delta B.
$$

Since $r^{37/40}/B=O(K^{-3/20}\log K)\to0$, the [lower estimate](../../lean/Counting/Relative/EdgeScore.lean) is $A-o(B)$ uniformly in the allowed spans.

For the reverse inequality fix $0<v<w<z$. The closed set $\{d:I_0(d)\ge w\}$ contains a neighborhood of zero. The closed-set estimate below uses only the interval law and the span total, so it is available independently of the endpoint result. It bounds the conditional mass of this set by $e^{-vB}$. In particular each individual size there satisfies

$$
 \log X_k(S)\le\log X(S)-vB=A+(z-v+o(1))B .
$$

Letting $v$ increase to $z$ proves the [endpoint estimate](../../lean/Counting/Relative/EdgeJoint.lean) $\log X_k(S)=A+o(B)$ and hence the log probability $(-z+o(1))B$.

Finally the interval maximum has [normalized deficit tending to zero](../../lean/Counting/LowerBounds/CriticalMaximum.lean). A feasible $k$ cannot exceed that maximum since a minimum-span ruler fits in the interval. Thus no subsequence of feasible pairs has a strictly negative limiting deficit. Finite negative deficits can occur, and $I_0$ is continuous across zero. The compact subsequence argument above now proves [uniformity on all feasible pairs](../../lean/Counting/Relative/EdgeCompact.lean).

**Maximum size at an exact span.** Take $n=S+1$ and let $k_*$ be the largest number of marks possible anywhere in $[0,n)$. Its realizing set has diameter at most $S$, so $L(k_*)\le S$. As $S\to\infty$ we have $d_{k_*}\to0$ by the interval maximum theorem. Thus the largest interval size also occurs at span exactly $S$, and

$$
 \log X_{k_*}(S)=A+o(B),\qquad
 \frac{X_{k_*}(S)}{X(S)}=\exp((-z+o(1))B).
$$

The [maximum-size count](../../lean/Counting/Relative/EdgeMaximum.lean) applies to both orientations and reflection classes. The fraction follows by subtracting the span expansion, or directly from the endpoint probability bound.

### The cost of selecting one size

Using the [total excess](../../lean/Counting/Relative/FineSingleExcess.lean) to bound the error at size $k$ would require an extra $6I_0(d_k)W$ in our sufficient horizon. We instead weight each gap and keep the size fixed throughout the estimate.

Fix $c>0$ and choose an integer $R\ge1$ with $cR\ge c+6$. Put $a=c\ell/(4K)$ and $t=(c-1)\ell$. In the soft row above use cutoff $RK$ for $Y$ and $2RK$ for $w$. Thus $Y$ uses the new $a$ and equals $RK+1$ past its cutoff. Through its cutoff take $w(x)=\log(1+Y_0(x)e^{t-4ax})$, with $Y_0(x)=x+e^{-ax}/a$ as before. The new row entries are

$$
 p_y(x)=Y(x)\exp(t-4ax-w(x)-w(x+y)).
$$

For fixed $c,R$ we eventually have $c,R\le K^{1/120}$ and $R<K$. The sum through $RK$ is at most $Y(y)$ by the soft row inequality. Each [remote entry](../../lean/Counting/Relative/FineTiltKernel.lean) is at most $(K^2+1)e^{-7\ell}$, so the remote sum through $n\le K^4$ is at most one. For a given distance, the number of [hits through the cutoff](../../lean/Counting/Relative/FineTiltTargets.lean) is at most $11K^{81/120}$. Indeed with $b=\lceil K^{1/3}\rceil$ the number times $b$ is at most $RK+b+b^3$ by the suffix deficit bound. Since $Y(y)\ge K/(K^{1/120}\ell)$, the extra mass $1+(11K^{81/120}+1)e^{\ell/6}$ is at most $Y(y)/\ell^2$ eventually. This proves the [weighted row bound](../../lean/Counting/Relative/FineTiltRow.lean) with the same factor $e^{1/\ell^2}$ for each legal suffix.

Write $P=4an+\sum_{i=1}^{2RK}(i-1)w(i)$. The [prefix tree](../../lean/Counting/Relative/FineTiltCapital.lean) now includes a factor $e^{tj}$ at depth $j$. Hence for $S<n$ and $H\ge 2RK$ the [excess at depth $m$](../../lean/Counting/Relative/FineTiltTail.lean) is at most

$$
 (m+1)(RK+1)\exp(P-tm+m/\ell^2-H\ell/6).
$$

For $m\le S$ the prefactor is at most $K^6$. The [critical cost estimate](../../lean/Counting/Relative/FineTiltCost.lean) gives

$$
 P-tm+18\ell\le A+\big(R_K(c)+(c-1)d_k\big)B,\qquad R_K(c)\to z/c.
$$

Here $R_K(c)$ is the [critical rate](../../lean/Counting/Interval/CriticalRate.lean) at zero capacity perturbation. The bulk term contributes $tK(K+1)/2$. Subtracting $tm$ leaves $(c-1)d_kB+t(K/2+1)$, with the last term covered by the finite rate allowance. As before $m\le 2K^2$ when the truncated count is positive, so [the depth cost](../../lean/Counting/Relative/FineTiltDepth.lean) adds at most $2B/\ell$.

Along any sequence $d_k\to d>0$ choose $c=\sqrt{z/d}$. Then $z/c+(c-1)d=z-I(d)$, and [the cutoff condition](../../lean/Counting/Relative/FineTiltRange.lean) $2RK\le H$ holds eventually for $H\ge(\varepsilon/2)W$. For a limiting deficit $d\le0$ take a fixed $c>\max(1,2z/\varepsilon)$. Then $(c-1)d\le0$ and $z/c<\varepsilon/2$. Approximating these choices by rationals preserves a strict margin. Continuity and the same compact subsequence argument as for the joint count give [uniformly](../../lean/Counting/Relative/FineTiltUniform.lean)

$$
 T_H(m,S)-V_k(S)\le\exp\big(A+(z-I_0(d_k)+\varepsilon/2)B-H\ell/6\big).
$$

The oriented count is at least $\exp(A+(z-I_0(d_k)-\varepsilon/2)B)$ eventually. The stated horizon then bounds the [relative excess](../../lean/Counting/Relative/FineTiltRatio.lean) by $e^{-vB}$. The number of symmetric words of this size is at most $P(S)$. Choose $u_0\ge0$ bounding $I_0$ on $E$. The mirror bound at speed $B$ with exponent $u_0+v+1$ and the point probability with error one imply that the [symmetric fraction within the size](../../lean/Counting/Relative/FineSizeMirror.lean) is at most $e^{-vB}$. Subtract the two nonnegative errors as in the simultaneous span proof.

### A common adaptive horizon for prescribed sizes

Use the same compact set and the same feasible pairs as in the joint enumeration theorem. The following choice trades some accuracy for a smaller table. It uses only truncated counts, even when the requested size has exponentially small probability.

**Theorem.** The search below gives a common integer $J$ such that, uniformly over all requested $(S,k)$ and every $H\ge J$,

$$
 J=o(W),\qquad
 1\le\frac{T_H(k-1,S)}{V_k(S)}\le 1+e^{-W},\qquad
 \left|\frac{T_H(k-1,S)}{2U_k(S)}-1\right|\le e^{-W}.
$$

All tables through $J$ together have at most $\exp(o(B))$ entries. For a single pair the same bounds hold with its own first accepted horizon. Taking $n=S+1$ again allows every sufficiently large integer span.

**Search.** At integer horizon $H=0,\ldots,n$ consider positive rationals $q$ with reduced numerator and denominator at most $K$. Retain $q$ only if $K\ge30$, $\ell\ge12000000$, $q\ell\ge4$ and some integer $1\le R<K$ satisfies

$$
 q,R\le K^{1/120},\qquad qR\ge q+6,\qquad 2RK\le H.
$$

The [finite grid](../../lean/Counting/Relative/FineGridFormula.lean) contains at most $(2K+1)K$ weights. For $b=\pi^2/12$ the rate in the weighted proof is explicitly

$$
 R_K(q)=(24+4q)\frac{\ell^2}{K}+\frac{3}{\ell^2}\left(q+\frac2\ell\right)
 +\frac{\ell}{K}+\frac bq+\frac b{q-3/\ell}+\frac{32}{q^2\ell}.
$$

If $T=T_H(k-1,S)>0$, evaluate the following margin to absolute error at most one for each retained $q$, stopping for this pair as soon as any estimate reaches one.

$$
 M=\log T-A-\left(R_K(q)+(q-1)d_k+\frac2\ell\right)B
     +H\ell/6-2W.
$$

Use $n$ if no test passes. For a shared table take the maximum of the individual stopping distances over $S$ in the given span range and $2\le k\le n+1$ with $d_k\in E$ and $S\ge L(k)$, using zero for an empty family. All requested sizes eventually lie in this finite search by positivity and $k-1\le S<n$. The rational weights enter only the test. Each horizon needs just one integer recurrence, regardless of how many weights are tested.

**Proof of accuracy.** An accepted estimate implies $M\ge0$. Thus the [weighted excess bound](../../lean/Counting/Relative/FineTiltDepth.lean) yields $T-V_k(S)\le T e^{-2W}$. Since $x=e^{-W}\le1/2$ eventually, $1/(1-x^2)\le1+x$. This gives the [oriented estimate](../../lean/Counting/Relative/FineCellTest.lean). The symmetric fraction is at most $e^{-B}\le e^{-W}$ eventually by the size mirror bound. The difference of the two nonnegative errors gives the [orbit estimate](../../lean/Counting/Relative/FineCellRatio.lean). Increasing $H$ can only remove extra words. The lower bound for the orbit ratio still follows from the exact oriented count and the mirror bound, even if the approximate margin is not monotone.

**Proof of early acceptance.** Fix $\eta>0$. For $H\ge\eta W$ the [finite rational grid](../../lean/Counting/Relative/FineGrid.lean) eventually contains a $q$ for each requested size satisfying

$$
 R_K(q)+(q-1)d_k+2/\ell+I_0(d_k)<z+\eta/24.
$$

For a positive limiting deficit $d$ choose a fixed positive rational near $\sqrt{z/d}$ so that $z/q+(q-1)d+I_0(d)<z+\eta/24$. For $d\le0$ take an integer $q>\max(1,24z/\eta)$. Then $I_0(d)=z$ and $(q-1)d\le0$, giving the same strict bound. Choose a fixed integer $R$ with $qR\ge q+6$. Both parameters eventually meet the grid conditions, since $W/K\to\infty$. The strict inequality survives by continuity and $R_K(q)\to z/q$. The compact subsequence argument then gives uniformity.

The joint lower bound gives $\log T\ge A+(z-I_0(d_k)-\eta/24)B$. Hence $M\ge\eta B/12-2W\ge2$ eventually, forcing [acceptance](../../lean/Counting/Relative/FineCellPass.lean) even with the allowed numerical error. In particular $H=\lceil\min(\eta/2,1)W\rceil\le n$ eventually, and applying the argument with $\min(\eta/2,1)$ gives [first acceptance](../../lean/Counting/Relative/FineCellStop.lean) by that horizon. Thus $J+1\le\eta W$ eventually for every $\eta>0$.

For each $H\le J$ the state budget obeys $\log Q(H)\le 3(J+1)\ell=o(B)$. Summing $(n+1)^3Q(H)$ through $J$ adds only $O(\log n)$ to the logarithm. The [individual](../../lean/Counting/Relative/FineCellTables.lean) and [shared](../../lean/Counting/Relative/FineSharedRatio.lean) theorems cover the exact margins. The shared result also permits any estimates satisfying the stated tolerance. These are asymptotic bounds on recurrence entries. They do not bound bit complexity or verify an implementation of real arithmetic or of membership in $E$.

### Conditional laws

For either sampling convention, the [event count](../../lean/Counting/Relative/FineSpanLaw.lean) for a set of deficits is bounded by the interval event count. Indeed each size contributes at most its oriented count, which injects into the corresponding interval size by starting at zero. The size families are disjoint. The denominator differs from $C(n)$ by at most a factor $e^W$. For a closed set, apply the interval upper bound with exponent strictly between $v$ and $w$, absorbing $W=o(B)$ to get the [closed-set estimate](../../lean/Counting/Relative/FineSpanClosed.lean).

For the [open-set estimate](../../lean/Counting/Relative/FineSpanOpen.lean), choose $y>x$ still in $G$ with $I(y)<v$. The size $k=\lfloor K^2/2-yW\rfloor+2$ has deficit tending to $y$ and supplies the lower bound by itself. Compactness of finite sublevel sets follows from the [interval rate proof](../../lean/Counting/LowerBounds/CriticalLDP.lean).

## The size of the reflection correction

Return to $K=\lfloor(3S)^{1/3}\rfloor-2$ and $A=(K^2/2)(\log K-1/2)$. The [two-term logarithmic estimate](../../lean/Counting/Relative/MirrorCount.lean) is

$$
 \log P(S)=\frac{K^2}{4}(\log K-1/2)+o(K^2).
$$

In particular for every $\varepsilon>0$ and all sufficiently large $S$,

$$
 P(S)\le V(S)\exp(-A/2+\varepsilon K^2).
$$

Let $F(n)$ count subsets of $[0,n)$ with at most $\lfloor(d-1)/2\rfloor$ pairs at every positive distance $d$. Set $a=\lfloor K^3/6\rfloor+1$ and $b=\lfloor S/2\rfloor+1$. We prove

$$
 F(a)\le 1+aP(S),\qquad P(S)\le(S+1)F(b).
$$

For the [upper bound](../../lean/Counting/Relative/MirrorUpper.lean), fix the gap count $r$. A palindrome has a [decomposition](../../lean/Counting/Relative/MirrorSplit.lean) into a left word of $\lfloor r/2\rfloor$ gaps, at most one central gap, and the reversed left word. Each pair on the left has a distinct reflected pair on the right, even if the halves share the central mark. Hence the left word starting at zero gives a set counted by $F(b)$. Its gaps and $S,r$ determine the entire palindrome. Sum over $0\le r\le S$.

For the [lower bound](../../lean/Counting/Relative/MirrorLower.lean), take a nonempty set counted by $F(a)$, with gap word $g$ of length $r$ and span $s$. The gap ceiling for capacity $d/2$ gives $2s+2r+2\le S$ for large $K$. Indeed $s\le K^3/6$ and the ceiling gives $r\le K^2/4+O(K)$, whereas $S\ge (K+2)^3/3$. Insert a central gap $x=S-2s$ between $g$ and its reverse. Below $x$ the pair count is exactly twice the left count. For $d\ge x$ it is at most $2r+1<x$. Recover $g$ from the first half of the gaps. There are at most $a$ translations and one empty set.

Finally apply the [linear capacity estimates](../../lean/Counting/Interval/LinearCount.lean) with slope $1/2$ and bounded error. For the lower estimate $K^3/6\le a\le(K+1)^3/6$, and for the upper estimate $b\le(K+4)^3/6$. Replacing $K$ by $K+3$ in $A/2$ costs $O(K\log K)$. Since $P(S)\ge1$ by the two-mark construction and both prefactors are polynomial, the two bounds give the stated logarithmic estimate. Combining it with the lower bound for $V(S)$ proves the fraction bound.

## Relative enumeration of the symmetric family

The small size of the reflection correction creates a separate counting problem. An error negligible compared with all rulers can still be much larger than the entire symmetric family. We give a recurrence with relative error measured against $P(S)$ itself.

Retain $K=\lfloor(3S)^{1/3}\rfloor-2$, $A=(K^2/2)(\log K-1/2)$ and $B=K^2/\log K$. Put $H=\lceil2400B/\log K\rceil$. Let $P_h(S)$ count positive palindromic gap words of sum $S$ satisfying the LM constraints only through $h$. The [relative estimate](../../lean/Counting/Relative/MirrorEquivalent.lean) is, for every sufficiently large integer $S$,

$$
 1\le \frac{P_{8H}(S)}{P(S)}\le 1+\exp(-292B).
$$

The recurrence below uses at most $\exp(80000B)$ distinct frontier and counter states before accounting for polynomial factors. In particular its table has $\exp(O(S^{2/3}/\log S))$ entries.

### Why a violation is visible on one side

Fix the number $m$ of gaps. Write a word as $l\,a\,l^{\mathrm{rev}}$ with $a$ empty or a single gap. For given $m,S$, the left half $l$ determines the whole word. Each distance $i\le H$ occurs in $l$ at most $f(i)=\lfloor(i-1)/2\rfloor$ times by reflection.

Suppose the truncated test passes but the full test fails at $d$. Then $8H<d\le m$. Across the cut just after $l$, at most $\lfloor d/2\rfloor$ additional pairs at distance $d$ can arise beyond those internal to the two pieces. Indeed the starting mark of a strictly crossing pair lies strictly to the left of the cut mark, at distance less than $d$ from it. All gaps are at least two, and each start determines at most one end. In the right piece $a\,l^{\mathrm{rev}}$ the central gap, if present, adds at most one pair to the count for $l^{\mathrm{rev}}$. Thus

$$
 d\le r_d(l\,a\,l^{\mathrm{rev}})\le 2r_d(l)+1+\lfloor d/2\rfloor.
$$

Consequently $r_d(l)\ge H$ for $H\ge1$. This [crossing bound](../../lean/Counting/Relative/MirrorCross.lean) handles both a central mark and a central gap.

### Counting the excess

Set $n'=\lfloor S/2\rfloor$, $u=(\log K)/6$ and use the weighted row with parameters $\beta,w,Y$ from the unrestricted-size proof. The [left halves of excess words](../../lean/Counting/Relative/MirrorExcess.lean) have length $\lfloor m/2\rfloor$ and sum at most $n'$. They obey the ordinary short-distance constraints through $K$ since $K\le H$ and $f(i)\le i-1$. The same row estimate therefore applies to every suffix. At each leaf we use the stronger half capacities in the cost and the witness $r_d(l)\ge H$ in the exponential reward. The [tree estimate](../../lean/Counting/Relative/MirrorTail.lean) bounds the excess at fixed $m$ by

$$
 (m+1)K\exp\left(\beta n'+\sum_{i=1}^K f(i)w(i)-uH\right).
$$

Since $2n'\le S$ and all prices are nonnegative, twice the cost before the reward is at most $\beta S+\sum_{i=1}^K(i-1)w(i)\le A+120B$. Also $uH\ge400B$. For large $K$, both $S+1$ and $K$ are at most $\exp(4B)$. Thus the [fixed-length excess](../../lean/Counting/Relative/MirrorPrice.lean) is at most $\exp(A/2-300B)$. Summing through $m=S$ gives

$$
 0\le P_{8H}(S)-P(S)\le\exp(A/2-296B).
$$

For the denominator, take $a_0=\lfloor K^3/6\rfloor+1$. The interval scale for $f$ at $a_0$ is exactly $K$ for large $K$, since $K^3<6a_0<(K+1)^3$. Applying the lower precision estimate with slope $1/2$ and parameter $1/\log K$ gives $\log F(a_0)\ge A/2-B/2$. The earlier central-gap construction gives $F(a_0)\le 1+a_0P(S)\le K^3P(S)$, using $P(S)\ge1$ for $S\ge2$. As $\log K\le B$, we get the [lower bound](../../lean/Counting/Relative/MirrorDenom.lean) $P(S)\ge\exp(A/2-4B)$. Division proves the [ratio bound and limit](../../lean/Counting/Relative/MirrorRelative.lean).

### A recurrence that preserves reflection

Grow the word from the two outer ends toward the center. At a node let $g$ be the right portion already chosen, in order from the current cut to the right endpoint. The opposite portion is $g^{\mathrm{rev}}$. Write $D$ for the remaining span and $r$ for the number of further pairs of gaps to choose. Use $c(0)$ equal to the empty word and $c(D)=[D]$ for $D>0$. Write $I_h(w)$ for the indicator of passing the constraints through $h$.

$$
 M_h(0,D,g)=I_h(g^{\mathrm{rev}}\,c(D)\,g),
$$

$$
 M_h(r+1,D,g)=I_h(g)\sum_{x=1}^{\lfloor D/2\rfloor} M_h(r,D-2x,xg).
$$

Sum $M_h(r,S,\varnothing)$ over $0\le r\le S$. Every palindrome chooses $r$ uniquely as half its gap count rounded down. Removing equal outer gaps is reversible, and the remaining central word is unique. An illegal right portion cannot become legal. This proves the [recursion](../../lean/Counting/Relative/MirrorFrame.lean) and its [equality with the truncated count](../../lean/Counting/Relative/MirrorEquivalent.lean).

To cache a value, only $r,D$ and the horizon-$h$ state of $g$ are needed. Indeed, if $g,l$ have equal states then prepending any fixed positive word preserves equality of the two states. For any palindromic completion $p$, replace $g$ by $l$ on the right of $g^{\mathrm{rev}}p g$, reverse the resulting word, and replace $g$ by $l$ on the right again. Each step preserves the test, including all pairs across the axis. The final word is $l^{\mathrm{rev}}p l$. This [state equivalence](../../lean/Counting/Relative/MirrorCache.lean) allows any representative at the first visit to a state. With $h=8H$, we have $h+1\le K^3$ and $(h+1)\log K\le8\cdot2402B$ eventually. The logarithm of the state bound is at most $4(h+1)\log K\le80000B$.
