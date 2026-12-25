# Exact finite sums for linear-multiplicity rulers

[Research overview](../../README.md) · [Lean entry points](../../lean/MainResults.lean)

[Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2)
asks two counting questions. We count all subsets of $[0,n)$ and, for
the second question, minimum-diameter rulers with **exactly $n$ marks**
up to translation and reflection. The formulas below use a finite recursion.
The [sparse inclusion-exclusion algorithm](#exact-counting-by-sparse-inclusion-exclusion) below gives smaller state bounds. We make no claim of a simple closed form or priority.

For the first question, John Akwei's [OEIS A400045](https://oeis.org/A400045) entry gives a recursive enumeration that stores all selected marks and updates their difference counts. The interval values below agree with the published sequence for $0\le n\le14$. The transfer here fixes the number of gaps and uses that number to bound the distances retained in the state.

## One transfer for both counts

Let $m$ be the eventual number of gaps. Generate the ruler from right to
left by prepending positive integer gaps. At the current left endpoint keep

* $F$, the offsets of the existing marks from this endpoint in $[0,m]$,
  including zero,
* $u_d$, the number of pairs already at distance $d$, for $1\le d\le m$.

For a new gap $x$ put $P_x=(x+F)\cap[1,m]$. The updated state is

$$
 T_x(F,u)=(\{0\}\cup P_x,\ u+\mathbf 1_{P_x}).
$$

For a state $s=(F,u)$ write $V(s)=1$ if $u_d<d$ for every tracked
positive distance, and zero otherwise. With $r$ gaps and span $D$ left,
define the finite sum

$$
 H_m(0,D,s)=V(s)\mathbf 1_{D=0},\qquad
 H_m(r+1,D,s)=V(s)\sum_{x=1}^D H_m(r,D-x,T_x(s)).
$$

Start with $N(m,D)=H_m(m,D,(\{0\},0))$. This counts oriented rulers
starting at zero with $m+1$ marks and diameter $D$.

**Proof.** Each distance has at most $m$ occurrences, since each mark
other than the last starts at most one pair at that distance. Hence
distances above $m$ automatically satisfy the bound. Positive shifts keep
discarded offsets above $m$. New pairs all start at the new endpoint and
have distinct distances, precisely $P_x$ in the tracked range. No later
step can repair a violation. The first generated gap separates disjoint
branches, and the terminal test enforces the exact span. The generated
list is in reverse order, which preserves every distance multiplicity.
This proves the recurrence and permits sharing a value for identical
$(r,D,F,u)$ at fixed $m$.

Lean checks [the state](../../lean/Counting/Exact/ShortState.lean), [the sum over disjoint
branches](../../lean/Counting/Exact/ShortTree.lean), [the characterization of leaves](../../lean/Counting/Exact/ShortWords.lean)
and [the span count](../../lean/Counting/Exact/ShortSpan.lean). The formal state includes
a redundant zero-distance counter, always zero on positive gaps.

## All interval rulers

$$
 C(n)=1+\sum_{a=0}^{n-1}\sum_{m=0}^{n-1}\sum_{D=0}^{n-1}
 \mathbf 1_{a+D<n}N(m,D).
$$

The empty set contributes one. Every other ruler has a unique starting
point $a$, gap count $m$ and span $D$. The gap list and $a$ recover
the set. In particular $N(0,0)=1$ contributes all singletons. The sum
over $a$ gives the factor $n-D$. See [the bijection](../../lean/Counting/Exact/ShortInterval.lean)
and [the total](../../lean/Counting/Exact/ShortTotal.lean).

## Minimum diameter with a fixed number of marks

For $n\ge1$ put $m=n-1$ and take

$$
 D_*=\min\{0\le D\le m(m+1): N(m,D)>0\}.
$$

This set is nonempty by the [constant gap witness](../../lean/Counting/Exact/ShortWitness.lean)
with all gaps $m+1$. Let $P(m,D)$ be the sum of the indicator of equality
with the reversed word over the accepted leaves of the recursion at $(m,D)$.
Then the exact answer is

$$
 E(n)=\frac{N(m,D_*)+P(m,D_*)}{2}.
$$

The [bounded search proof](../../lean/Counting/Exact/FirstSpan.lean) identifies
$D_*$ with the least diameter of an admissible point set with $m+1$ marks.
The theorem `LMTransfer.exact_minimum` takes only $m$ as input.
The case $m=0$ gives the singleton class at diameter zero.

Each reversal orbit contributes two to the numerator, including a singleton
orbit whose only word is fixed. The [orbit proof](../../lean/Counting/Exact/ShortOrbit.lean)
also identifies the resulting classes with the point-set definition.
The fixed-word term can require extra enumeration. It is not obtained
from the scalar memoized count alone.

### When the fixed-word term disappears

Write $m=K(K+1)/2+t$ with $0\le t\le K$, and let $D_0$ be the greedy
gap sum, taking $i$ copies of $i+1$ for $1\le i\le K$ and then $t$
copies of $K+2$. If $K\ge3$ and $N(m,D_0)>0$, then

$$
 E(n)=N(m,D_0)/2.
$$

The [greedy equality criterion](../../lean/Foundations/Greedy.lean) forces this inventory.
Gaps 2 and 4 occur once and three times respectively. A palindrome has
at most one symbol of odd multiplicity, so every orbit has two elements.
The condition on $N$ can be tested directly. No all-size attainment
theorem is assumed. See [free reversal](../../lean/Counting/Exact/FreeReflection.lean),
[the transfer identity](../../lean/Counting/Exact/ShortSpan.lean) and [the equivalent
adjacency product with a rejection term](../../lean/Counting/Exact/FreeProduct.lean).

Run `python -B tools/check_transfer.py` for small comparisons with exhaustive
point-set counts. The Python implementation is a separate check. The
formal proofs concern the Lean definitions.

## Exact counting by sparse inclusion-exclusion

**Theorem.** With memoization and integer arithmetic the following exact counts have the indicated upper bounds on bit operations and space.

| Count | Upper bound |
| --- | --- |
| All LM subsets of an interval of length $n$ | $\exp(O(n^{4/9}\log n))$ |
| Minimum span with $n$ marks, modulo translation and reflection | $\exp(O(\sqrt n\log^2 n))$ |
| All sizes at that span, modulo translation and reflection | $\exp(O(n^{2/3}\log n))$ |

These are asymptotic complexity bounds. In the last two rows we use the greedy span for sufficiently large $n$, justified by the attainment proof in the [minimum-diameter chapter](optimal.md). Smaller exceptional inputs can use the preceding finite search. The fixed-size relative approximation in the [joint sieve](relative-transfer.md#a-sieve-for-joint-distance-violations) uses a smaller order of inclusion-exclusion. Here a deterministic estimate makes the error exactly zero.

### How many distances can fail?

Take an integer $K\ge1$, $m\le K^2$ and a set $A$ of at most $m+1$ integer marks in the nonnegative half-line. Write $r_d$ for the number of increasing pairs with difference $d$, with $r_0=0$. Suppose only that $r_d\le K$ for $0<d<K$. Define

$$
 p(K)=1+\sum_{j=1}^K\left\lfloor\frac{8K}{j}\right\rfloor
 \le 1+8K(1+\log K).
$$

Fewer than $p(K)$ distances $d\ge K$ can have $r_d\ge d$. To prove this, split the line into cells $[iK,(i+1)K)$ with occupancies $c_i$. Each same-cell pair has distance below $K$, so

$$
 \sum_i c_i^2\le |A|+2\sum_{d<K} r_d\le 4K^2.
$$

For a distance in $[jK,(j+1)K)$ the two cell indices differ by $j$ or $j+1$. For each shift $s$, summing $2c_i c_{i+s}\le c_i^2+c_{i+s}^2$ gives $\sum_i c_i c_{i+s}\le\sum_i c_i^2$. Thus the block contains at most $8K^2$ pairs. Each violating distance in this block uses at least $jK$ of them. Also $r_d\le m$ for positive $d$ since the last mark cannot be a start. Summing the integer bounds over $1\le j\le K$ proves the claim. See the [cell inequality](../../lean/Counting/Relative/JointCell.lean) and [packing bound](../../lean/Counting/Relative/JointPacking.lean). The proof allows arbitrary dependence between the distances.

### The exact sum

Fix $m$ gaps and span $S$. First impose the LM constraints through $64K$. This cutoff is convenient for sharing the relative sieve's recurrence. Put $F=[64K+1,m]\cap\mathbb{Z}$. Let $A_D$ consist of the surviving oriented words in which every $d\in D$ violates its constraint, regardless of the other distances in $F$. Then

$$
 N(m,S)=\sum_{j=0}^{p(K)-1}\ \sum_{D\subseteq F,\ |D|=j}(-1)^j |A_D|.
$$

Indeed a word has a set $B$ of violations of cardinality below $p(K)$. It contributes the full alternating sum over subsets of $B$, which is one for $B$ empty and zero otherwise. The same identity holds with the initial family restricted to any subfamily, in particular palindromes. This [identity](../../lean/Counting/Relative/JointExact.lean) counts each word once before taking reflection classes.

**General spans.** Use the [projected transfer](../../lean/Counting/Relative/JointVisit.lean) for each $D$. Take $H=64K+m$ as the offset cutoff. Keep the offset set through $H$ as above, retaining counters only through $64K$ and on $D$. Reject immediately on a violation through $64K$. At exhaustion require zero remaining span and at least $d$ hits for every $d\in D$. The offset update is independent of the counters. Addition of new hits commutes with projection onto any set of coordinates. This proves the recurrence, since reversing the generated word preserves each distance multiplicity.

For an interval with $n>0$, choose $b=\lceil n^{1/3}\rceil$ and $K=2b$. A valid word of span below $n$ has $m\le K^2$. Indeed each gap of size $i<b$ leaves deficit $b-i$ against price $b$, and there are at most $i$ such gaps. Hence $bm\le S+b^3\le2b^3$. The [interval sum](../../lean/Counting/Relative/JointInterval.lean) uses zero above this length bound and includes translations, singletons and the empty set. For $n=0$ the answer is one.

**Minimum span.** Now use the layer parameter $K$ with $m=K(K+1)/2+t$, $0\le t\le K$. At the greedy span, the initial constraints force the cheapest gap inventory and every adjacent pair sums to at least $K+2$. For $K\ge128$ we have $64K\le m\le K^2$. Compute the same intersections using the [inventory window](../../lean/Counting/Relative/JointWalk.lean), rejecting a forbidden adjacency at the time of insertion. The first $2K$ gaps of the current suffix suffice because $2K+2$ gaps span at least $(K+1)(K+2)>m$. Reversal acts freely by the odd multiplicities argument. Thus whenever this count is positive it is exactly twice the number of minimizing classes.

**All sizes at the greedy span.** No valid ruler here has more gaps than the greedy inventory, by the greedy lower bound. For each permitted gap count $r$, apply the general-span procedure with $m=r$. Add the corresponding count of palindromes, then divide the total by two. To compute the [palindrome intersections](../../lean/Counting/Relative/JointMirror.lean), choose the outermost matching gaps first. If $L$ is the remaining span, a choice $x$ in $[1,\lfloor L/2\rfloor]$ consumes $2x$. Prepend $x$ to the right half $g$. After $\lfloor r/2\rfloor$ choices use the empty center for $L=0$ and the single gap $L$ otherwise. Test the length, near constraints and selected violations on the complete word. Prune an invalid near count in $g$ since it persists in the full word.

For caching, retain the half length and its projected state, together with the recursion parameters. If $g,l$ have the same length and state, every common prefix gives the same projected state after prepending. Given a palindromic middle $p$, replace $g$ by $l$ on the right of $g^{\mathrm{rev}} p g$. Reverse the resulting mixed word, preserving all tests, then replace the right half again. The result is $l^{\mathrm{rev}} p l$. This [two-step replacement](../../lean/Counting/Relative/JointCache.lean) includes all pairs crossing the axis. One representative per state suffices even for the terminal test.

### State counts and bit costs

There are at most $p(K)(K^2+1)^{p(K)}$ sets to process. Generate each size directly by increasing indices. The number of selected and near counters together is at most $64K+1+p(K)$, each between zero and $m$. With forced inventory there are at most $(K+2)^{K+1}$ remaining inventories and $(K+3)^{2K}$ padded windows. Thus the total state bound is $\exp(O(K\log^2 K))$.

In the general transfer, a retained offset corresponds to a mark within $H$ of the endpoint. If there are $q$ such marks, the first $q-1$ gaps span at most $H$. For any integer $1\le c\le64K$, the same gap deficit estimate gives

$$
 cq\le H+c+c^3.
$$

Only states passing the near checks need to be stored. To see why the encoding covers both transfers, start with the empty word and allow any positive gap at each step, ignoring the span budget and stopping after at most $m$ steps. By the projection identity, induction on the depth gives exactly the projections of positive gap words of that length. The ordinary transfer follows these steps directly. The palindrome transfer prepends to a half-word, so its projections follow the same steps for at most $\lfloor m/2\rfloor$ gaps. The completed palindrome is tested directly without storing a new state. In either transfer the near checks on the projection agree with those on its word.

Set $a=\lceil K^{1/3}\rceil$ and $c=a^2$. Then $c\le64K$ and $q\le68a^4$ since $H\le64K+K^2$. Hence a sorted list padded with an extra symbol encodes the frontier in $O(K^{4/3}\log K)$ bits. The counter and subset costs of $O(K\log^2 K)$ bits fit within this order. This gives $\exp(O(K^{4/3}\log K))$ states including the polynomial factors for span, lengths and translations. Substitution of the two scales for $K$ gives the displayed bounds.

Each state has polynomially many children, and each update and key comparison takes polynomial time. A representative word for a palindrome state also uses polynomial space. Even without cancellation a continuation count is at most $(S+1)^m$, and summing absolute values across intersections and outer parameters still uses only polynomially many bits. Thus exact integer arithmetic and memoization preserve the stated orders. Lean verifies the [state encoding](../../lean/Counting/Relative/JointSpace.lean) and [finite aggregate bounds](../../lean/Counting/Relative/JointAggregate.lean) for fixed recursion parameters. The asymptotic substitutions and bit costs of a memoized implementation are the written argument above.

## Arbitrary thresholds and joint violations

A bound on the number of violations ignores which distances occur together. The following two tests use the actual distances. They apply to any finite family $X$ of finite subsets of the nonnegative integers. Write $C_A(d)$ for the number of $x\in A$ with $x+d\in A$. In particular $C_A(0)=|A|$, unlike the convention for $r_0$ above. For a finite set $F$ of distances with integer thresholds $\tau(d)\ge0$, let

$$
 B_A=\{d\in F:C_A(d)\ge\tau(d)\},\qquad
 f_D(d)=\tau(d)\mathbf{1}_{d\in D}
$$

for $D\subseteq F$, taking $f_D=0$ outside $F$. An integer upper capacity $c(d)$ corresponds to $\tau(d)=c(d)+1$.

**Shift test.** For a finite template $T$ of nonnegative integers and $a\ge0$ integral put

$$
 H(T,a,f)=\sum_{t,u\in T}f(|t+a-u|).
$$

For every $A$, $H(T,a,C_A)\le H(T,0,C_A)$. Indeed let $v_i$ count representations $i=x+t$ with $x\in A$ and $t\in T$, extending by zero to all integers. Counting solutions to $x+t+a=y+u$ gives $H(T,a,C_A)=\sum_i v_i v_{i+a}$. The claim follows by summing $2v_i v_{i+a}\le v_i^2+v_{i+a}^2$. Thus a uniform upper bound $b$ on $H(T,0,C_A)$ gives the necessary condition $H(T,a,f_D)\le b$ for $D\subseteq B_A$. For example, one can bound the diagonal by $|T|$ times a size bound and the other terms by known capacities at positive differences of template elements.

**Common starts.** For every finite $T$ we also have

$$
 2\sum_{t\in T}C_A(t)\le 2|A|+\sum_{t,u\in T,\ t\ne u}C_A(|t-u|).
$$

For each $t$ take the set of starts counted by $C_A(t)$. A start belonging to $k$ such sets contributes at most $1+\binom{k}{2}$ memberships since $k\le 1+\binom{k}{2}$. A start common to $t$ and $u$ maps injectively to a start at distance $|t-u|$ by adding $\min(t,u)$. Summation proves the bound, with ordered pairs in the displayed sum. A uniform bound $b$ on its right side therefore requires $2\sum_{t\in T}f_D(t)\le b$.

For instance, among six-mark sets with $C_A(1)=0$, the thresholds $\tau(10)=\tau(11)=4$ can each be exceeded separately by a six-term arithmetic progression. They cannot both be reached, since the two sets of starts must be disjoint. This example concerns general capacities.

**Weighted identity.** Choose any finite lists of these tests with bounds valid throughout $X$. Let $\mathcal D$ consist of the subsets of $F$ passing all tests. In any commutative ring, for weights $w_A$ and variables $z_d$,

$$
 \sum_{A\in X} w_A\prod_{d\in B_A}z_d
 =
 \sum_{D\in\mathcal D}
 \left(\sum_{A\in X,\ D\subseteq B_A}w_A\right)
 \prod_{d\in D}(z_d-1).
$$

Expand each factor as $1+(z_d-1)$. Every resulting subset of $B_A$ passes both tests because $f_D\le C_A$ pointwise. Interchanging the two finite sums gives the identity. Setting all $z_d=0$ selects the sets with no violation. The tests are necessary only. The formula gives no general bound on the cost of the remaining intersection sums and does not improve the preceding LM exponents by itself. See the [shift proof](../../lean/Counting/Relative/JointProfile.lean) and [combined identity](../../lean/Counting/Relative/JointDifference.lean).
