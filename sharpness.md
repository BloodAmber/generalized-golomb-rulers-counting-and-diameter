# A matching lower bound for the rejected fraction

Supplement to [Theorem 6](superlinear.md), 19 December 2026. This argument
has a finite enumeration check. Its lower bound is outside the current
Lean proof.

Fix the full inventory $b_i=f(i)$ for $1\le i\le K$, where
$f(i)\sim ci^p$, $c>0$, $p>1$. Write $T=K+1$. Choose a word uniformly
among all permutations of this multiset with adjacent sums at least $T$.
The probability $\varepsilon_K$ of violating at least one distance
constraint satisfies, for some $C>c_0>0$ and all large $K$,

$$
 e^{-CK^p}\le\varepsilon_K\le e^{-c_0K^p}.
$$

The upper bound is [verified in Lean](lean/PowerMarks.lean). We prove the
lower bound by forcing a violation at the single distance $T$.

## The joint law of directed complementary pairs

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

## Forcing excess at distance T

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
