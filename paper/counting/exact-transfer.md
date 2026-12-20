# Exact finite sums for linear-multiplicity rulers

[Research overview](../../README.md) · [Lean entry points](../../lean/MainResults.lean)

[Gupta and O'Bryant, Problem 5](https://arxiv.org/abs/2605.14229v2)
asks two counting questions. We count all subsets of $[0,n)$ and, for
the second question, minimum-diameter rulers with **exactly $n$ marks**
up to translation and reflection. The formulas below use a finite recursion.
Their running time can be large. We make no claim of a simple closed form,
a complexity improvement over enumeration in the worst case, or priority.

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
