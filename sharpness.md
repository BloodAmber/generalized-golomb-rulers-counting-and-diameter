# A matching lower bound for the rejected fraction

Supplement to [Theorem 6](superlinear.md), 19 December 2026.
[Sharpness.sharp_rejection](lean/SharpRejection.lean) proves both bounds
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

The upper bound is [proved in Part III](lean/PowerMarks.lean). We give the
insertion proof of the lower bound used by Lean, followed by a separate
probabilistic derivation.

## Lower bound by insertion

Label copies distinctly. In the [insertion order](lean/Adjacency.lean)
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

## Alternative argument using successors

The remaining distributional identity has a finite check. The Lean proof
above bypasses this identity.

### The joint law of directed complementary pairs

For each $2i<T$ let $X_i$ count adjacent occurrences of the ordered pair
$(i,T-i)$. For any inventory with at least one allowed word, define

$$
 D_i=1+\sum_{j=T-i}^K b_j-\sum_{j<i}b_j,\qquad B_i=b_{T-i}.
$$

The variables $X_i$ are mutually independent with laws

$$
 \Pr(X_i=r)=\frac{\binom{B_i}r\binom{D_i-B_i}{b_i-r}}{\binom{D_i}{b_i}}.
$$

To see this, distinguish copies by labels and use the successor
construction in Section 1 of [Part III](superlinear.md). Each partial
assignment has the same number of next choices at a given step. Thus
uniform choices produce a uniform labelled word. Forgetting labels gives
a uniform ordinary word since every fibre has size $\prod_i b_i!$.

When the block of sources of type $i$ begins, all earlier targets belong
to its allowed set by nesting. None has type $T-i$, since every earlier
source is strictly smaller than $i$. Exactly $D_i$ targets remain,
including the dummy if still unused. A source in this block has no
incoming edge, since $2i<T$. It cannot close a cycle by pointing to itself
and no other closure is possible. Hence its block draws $b_i$ targets
without replacement from $D_i$, of which exactly $B_i$ are successes.
This conditional law is constant over every preceding history, proving
the joint assertion. Cutting at the dummy preserves all counted edges.

### Forcing excess at distance T

Take $J=\{i:K/4\le i\le K/3\}$, of size at least $K/13$ eventually.
Uniformly there,

$$
 b_i,B_i\asymp K^p,\qquad D_i\asymp K^{p+1}.
$$

For the last estimate divide by $cK^{p+1}$ and put $x=i/K$.
The limiting function $[1-(1-x)^{p+1}-x^{p+1}]/(p+1)$ has a positive
minimum on this compact interval. The convergence follows by summing
the two-sided power bounds beyond any fixed cutoff.

Choose $L>13c$ and $r=\lceil LK^{p-1}\rceil$. Then $r|J|>f(T)$
eventually. For a specified pattern of exactly $r$ successes in the
$b_i$ draws, each success has conditional probability at least
$(B_i-r)/D_i\ge a/K$ and each failure has conditional probability at
least $1-B_i/(D_i-b_i)\ge1-A/K$ for positive constants $a,A$.
The patterns are disjoint, giving

$$
 \Pr(X_i=r)\ge
 \binom{b_i}r(a/K)^r(1-A/K)^{b_i}
 \ge \left(\frac{a b_i}{Kr}\right)^r e^{-2Ab_i/K}
 \ge e^{-C_1K^{p-1}}.
$$

Here $\binom br\ge(b/r)^r$ by the product formula, and $A/K\le1/2$
eventually. Independence over $J$ gives probability at least
$e^{-C_2K^p}$ that every one of these counts equals $r$. Each counted
pair of consecutive gaps yields a distinct pair of marks at distance
$T$, so the word fails. This proves the lower bound.

[The exact check](check_complements.py) enumerates all feasible nonempty
inventories with $2\le K\le7$, multiplicities in $\{0,1,2\}$ and at most
nine gaps. It compares every joint outcome, including zero-frequency
outcomes, using rational arithmetic.
