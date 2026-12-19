# A matching lower bound for the rejected fraction

Supplement to [Theorem 6](superlinear.md), 19 December 2026.
[Sharpness.sharp_rejection](../../lean/Diameter/Rejection/SharpRejection.lean) proves both bounds
for the same fraction, using the count of minimizing point sets with
minimum zero. Distinct reflections count separately. This is an
AI-generated research draft awaiting peer review.

Fix the full inventory $b_i=f(i)$ for $1\le i\le K$, where
$f(i)\sim ci^p$, $c>0$, $p>1$. Write $T=K+1$. Choose a word uniformly
among all permutations of this multiset with adjacent sums at least $T$.
The probability $\varepsilon_K$ of violating at least one distance
constraint satisfies, for some $C>c_0>0$ and all large $K$,

$$
 e^{-CK^p}\le\varepsilon_K\le e^{-c_0K^p}.
$$

The upper bound is [proved in Part III](../../lean/Diameter/Superlinear/PowerMarks.lean). Lean checks two proofs of the lower bound, one by insertion comparison and one by the joint law of directed complementary pairs.

## Lower bound by insertion

Label copies distinctly. In the [insertion order](../../lean/Foundations/Adjacency.lean)
a letter is added to the word already built from the tail of the order.
Call letters with $2i<T$ low and all others high. Low letters enter in
increasing order of weight. A new letter is compatible with every high
letter already present and with no low letter already present. For each
remaining inventory the number of positions for the next insertion is
constant across legal words. Indeed, if the current length is $m$ and
there are $l$ low letters, exactly $m+1-2l$ slots are available. Each low
letter blocks both adjacent positions and no two low letters touch.
Deleting the latest letter recovers the predecessor, so the uniform
choices produce a uniform labelled word. Each unlabelled word has the
same number of labellings.

Count the directed pairs $(i,T-i)$ starting at low letters. No subsequent
insertion can split an existing pair of this form since it would have to
touch the low letter. When a low letter $i$ enters, every copy of $T-i$
is already present. Otherwise that high letter would be inserted later,
when it would have to be incompatible with $i$. Insertion immediately
before a copy of $T-i$ creates a hit unless its left neighbour is low.
Such a neighbour must be at least $i$ by adjacency and at most $i$ by
insertion order. Thus at least $b_{T-i}-b_i$ choices give a new hit
regardless of the preceding history.

Put $J=\{i:K/4\le i\le K/3\}$, $M=\sum_i b_i$ and $N=\sum_{i\in J} b_i$.
Uniformly on $J$ we have $b_i\gg K^p$ and $b_{T-i}-b_i\gg K^p$ since
$T-i\ge 2i$ and $p>1$. Hence $N\asymp M\asymp K^{p+1}$. Choose $b>0$
small enough that $q=b/K$ satisfies $qM\le b_{T-i}-b_i$ throughout
$J$. Each of the $N$ insertions then has conditional probability at
least $q$ of increasing the hit count.

More explicitly, for a nondecreasing function $F$ of the number of hits,
averaging the next insertion starting from $h$ hits gives at least
$(1-q)F(h)+qF(h+1)$ on these steps, and at least $F(h)$ on every other
step. Both operators preserve monotonicity. Iterating with the indicator
of reaching $r=f(T)+1$ bounds the rejected fraction below by

$$
 \Pr\{\mathrm{Bin}(N,q)\ge r\}
 \ge \binom Nr q^r(1-q)^{N-r}.
$$

The comparison uses only the conditional lower bound. The actual
insertions may be dependent. Since $qN\asymp r\asymp K^p$, choose a
constant $0<s\le1$ with $sr\le qN$. Eventually $r\le N$ and $q\le1/2$.
The inequalities $\binom Nr\ge (N/r)^r$ and
$\log(1-q)\ge-2q$ give the lower bound
$\exp(r\log s-2qN)\ge\exp(-CK^p)$. Each counted adjacent pair contributes
a distinct occurrence of distance $T$, so reaching $r$ forces rejection.

## Exact joint distribution by insertion

The same insertion experiment gives a distributional identity. [InventoryJoint](../../lean/Counting/Complements/InventoryJoint.lean) proves the exact formula below. [PoolBounds](../../lean/Counting/Complements/PoolBounds.lean) checks the population sizes for every feasible inventory, including types with zero copies.

### The joint law of directed complementary pairs

Take $T=K+1$ and arbitrary nonnegative integer multiplicities $b_1,\ldots,b_K$ admitting at least one adjacency word. For $1\le i$ with $2i<T$, let $X_i$ count consecutive ordered pairs $(i,T-i)$ in the ordinary word, in linear order. Put

$$
D_i=1+\sum_{j=T-i}^K b_j-\sum_{j<i}b_j,\qquad B_i=b_{T-i}.
$$

For every subset $S$ of these indices and every family of nonnegative integers $(k_i)_{i\in S}$,

$$
\Pr(\forall i\in S,\ X_i=k_i)=
\prod_{i\in S}\frac{\binom{B_i}{k_i}\binom{D_i-B_i}{b_i-k_i}}{\binom{D_i}{b_i}}.
$$

The probability is uniform over distinct ordinary adjacency words. A factor is zero when $k_i>b_i$. We have $D_i\ge\max(B_i,b_i)$. Indeed, every letter at most $i$ except possibly the final one has a different successor position of type at least $T-i$. Applying the same argument to letters strictly smaller than $i$ excludes targets of type $T-i$. These two counts prove the inequalities.

**Proof.** Work with the insertion order of [Part III](superlinear.md#1-the-adjacency-model). When a copy of type $i$ enters, all copies of type at least $T-i$ are present. Otherwise a later high letter compatible with $i$ would have to enter next to a population in which it is incompatible with every prior low letter. All lower types are present as well. If $n$ copies of $i$ have entered, the total number of available slots is $D_i-n$ by [DrawModel](../../lean/Counting/Complements/DrawModel.lean).

[PairInserts](../../lean/Counting/Complements/PairInserts.lean) proves that an insertion preserves every old directed complementary pair. A new one can arise only at the inserted letter. Consider the slots immediately before a target of type $T-i$. Such a slot is blocked precisely when the preceding letter is low. Adjacency forces this preceding low letter to be at least $i$, and the insertion order makes it at most $i$. The slot at the beginning has no preceding letter. Thus if $h$ pairs of this type have already formed, exactly $B_i-h$ slots create a new one. [PairSlots](../../lean/Counting/Complements/PairSlots.lean) proves this equality including both ends of the list.

Write $H_n(k)$ for the hypergeometric mass with parameters $D_i,B_i,n$. Suppress $i$ in $D_i,B_i$. [DrawStep](../../lean/Counting/Complements/DrawStep.lean) proves

$$
(D-n)H_{n+1}(k)=(D-n-B+k)H_n(k)+(B-k+1)H_n(k-1),
$$

with the second term zero at $k=0$. This follows by multiplying through by the binomial denominator and using $(k+1)\binom b{k+1}=(b-k)\binom b{k}$. [PairBranch](../../lean/Counting/Complements/PairBranch.lean) proves the identical recurrence for joint event counts at the children of each word, with every other coordinate fixed.

[JointStep](../../lean/Counting/Complements/JointStep.lean) checks that each already active coordinate other than the inserted type retains its parameters. A type with no copies has point mass at zero. [LabelJoint](../../lean/Counting/Complements/LabelJoint.lean) inducts from the empty word, summing the two terms over all predecessor words. The result is the number of labelled words times the product of the marginal masses. This argument also handles empty branches. [ComplementLaw](../../lean/Counting/Complements/ComplementLaw.lean) removes labels by the constant fibre size $\prod_i b_i!$. Finally [InventoryJoint](../../lean/Counting/Complements/InventoryJoint.lean) expresses the two counts defining the population as inventory sums. Taking arbitrary $S$ gives mutual independence. $\square$

The [earlier successor argument](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/sharpness.md#the-joint-law-of-directed-complementary-pairs) is preserved separately. The insertion proof gives both the labelled count and the probability for ordinary words.

### Alternative application to excess at distance T

[JointRate](../../lean/Counting/Complements/JointRate.lean) proves the asymptotic lower bound by the joint law. The two proofs feed the same final counting argument in [SharpRejection](../../lean/Diameter/Rejection/SharpRejection.lean), giving `sharp_rejection` and `sharp_rejection_joint`.

Take $J=\{i:7K/24\le i\le K/3\}$, of size at least $K/25$ for $K\ge600$.
Uniformly there,

$$
 b_i,B_i\asymp K^p,\qquad D_i\asymp K^{p+1}.
$$

For the upper bound, $D_i$ is at most one plus the total inventory.
For the lower bound put $m=\lceil K/4\rceil$. By
[ComplementBand](../../lean/Diameter/Rejection/ComplementBand.lean), for some fixed $\delta>0$
and all sufficiently large $K$, both $b_j$ and $B_j-b_j$ are at least
$d=\delta K^p$ throughout $m\le j\le K/3$. By [full_layer_count](../../lean/Diameter/Superlinear/PowerMarks.lean), the set of admissible adjacency words is nonempty for all sufficiently large $K$. Thus [feasibility](../../lean/Counting/Complements/PoolBounds.lean) gives $D_m\ge b_m$.
From the inventory sums,
$$
 D_{j+1}-b_{j+1}=D_j-b_j+B_{j+1}-b_{j+1}.
$$
Consequently $D_i-b_i\ge(i-m)d\ge Kd/48$ on $J$.
[PoolGrowth](../../lean/Counting/Complements/PoolGrowth.lean) proves this estimate, including the
integer endpoints and the validity of the subtractions.

Write $N=b_i$, $D=D_i$, $B=B_i$ and $z=K^{p-1}$. By
[BandUpper](../../lean/Counting/Complements/BandUpper.lean), choose a fixed $C>0$ with
$N,B,f(T)\le CKz$ and $D\le CK^2z$ eventually. Take
$r=\lceil26Cz\rceil$. Then $r|J|>f(T)$ and $r\le (26C+1)z$
since $z\ge1$. Put $a=\delta/(2C)$ and $A=48C/\delta$.
With $u=a/K$ and $q=A/K$ we have $Du\le\delta Kz/2\le B-r$
and $B\le(D-N)q$ uniformly on $J$ for large $K$.
Eventually $q\le 1/2$ and $r\le N$. Set $v=1-q$.

For $0\le n\le N$ and $0\le k\le r$, [DrawLower](../../lean/Counting/Complements/DrawLower.lean)
proves $H_n(k)\ge\binom nk u^k v^n$. At $n=0$ both sides agree.
For $n<N$ the first coefficient in the recurrence above, divided by
$D-n$, is at least $v$. For $k>0$ the second is at least $u\ge uv$.
The two lower bounds combine by Pascal's identity, with only the first
term needed at $k=0$. This gives

$$
 \Pr(X_i=r)\ge
 \binom{b_i}r(a/K)^r(1-A/K)^{b_i}
 \ge s^r e^{-2Ab_i/K}
 \ge e^{-C_1K^{p-1}}.
$$

Indeed, [JointParameters](../../lean/Counting/Complements/JointParameters.lean) takes
$s=\min(1,a\delta/(26C+1))$, so $sr\le u b_i$ uniformly and
$C_1=2AC-(26C+1)\log s>0$ works. [BinomialLower](../../lean/Diameter/Rejection/BinomialLower.lean)
uses $b^r\le\binom br r^r$ and $\log(1-q)\ge-2q$.
[JointLower](../../lean/Counting/Complements/JointLower.lean) combines this estimate with the exact
joint law to bound the probability of $X_i=r$ for all $i\in J$ below by
$\exp(\sum_{i\in J}(r\log s-2q b_i))$. Since $|J|\le K$, this is at least
$e^{-C_1K^p}$. [JointExcess](../../lean/Counting/Complements/JointExcess.lean) counts each adjacent
position at most once by its first letter. The number of contiguous
segments of sum $T$ is therefore at least $r|J|>f(T)$, so the word fails.

[The exact check](../../tools/check_complements.py) enumerates all feasible nonempty
inventories with $2\le K\le7$, multiplicities in $\{0,1,2\}$ and at most
nine gaps. It compares every joint outcome, including zero-frequency
outcomes, using rational arithmetic.
