# Formal proof guide for Part III

The two conclusions below are **conditional**. Both require a proof of
[`Superlinear.rare`](LayerReduction.lean) for some fixed positive $a$.
The [manuscript](../superlinear.md) gives the probabilistic argument.
Its full verification in Lean remains open.

* [AllSizesReduction](AllSizesReduction.lean) proves
  `all_sizes_of_rare` for every sufficiently large number $m$ of gaps
  ($m+1$ points). It exhibits a minimizing word with the greedy sum.
* [ExactReduction](ExactReduction.lean) proves `enumeration_of_rare`.
  On a full layer $K=n+1$ it identifies the optimal words, verifies the
  candidate product formula and bounds the relative loss by
  $\exp(-(a/2)n^p/\log n)$. Words retain their orientation.

## Uniform estimates

Use threshold $T=n+2$, with $b_i=f(i)$ for $1\le i\le n$ and
$b_{n+1}=v$. The usable range is $0<v\le f(n+1)$ and
$(n+1)f(1)\le v$. Assume $f(i)/i^p\to c>0$ and $p>1$.

[PowerEnvelope](PowerEnvelope.lean) compares the inventory on either
side of a moving cut to linear functions. [CoreShift](CoreShift.lean)
separates the endpoint correction $v-b_1$.
[SuperProfile](SuperProfile.lean) then gives, for each fixed positive
integer $d$ and all sufficiently large $n$,

$$
 (H_{j+1}/A)^d\ge (j/n)^{d+1},\qquad 1\le j\le n.
$$

Here $H_i$ is the allowed tail mass and $A=\sum_i a_i$.
For $0<\eta<1$ put $V=(1+\eta)cn^p$.
[UniformPeak](UniformPeak.lean) gives $A^2\le(n+1)V$, $Aa_i\le V$
and $Aa_{j+1}\le V(j/n)^{(p-1)/4}$ for $1\le j<n$.
The first letter uses $(Aa_1)v=A^2 b_1$ separately.

## From paths to optimal words

[LayerSurvivors](LayerSurvivors.lean) requires at least $(n+2)f(1)$
unused pairs at every distance $d\ge T$. The hypothesis `rare` bounds
the sum of the stationary path masses of candidates failing this test
by $\exp(-a n^p/\log n)$ uniformly over usable $v$. Candidates already
have the prescribed inventory.
[SuperTransfer](SuperTransfer.lean) absorbs the cost of passing to a
uniform candidate into half the exponent.

For $K=n+1$, a full layer uses $v=f(K)$. For a partial layer above $K$
with positive $t\ge(K+1)f(1)$ take $n=K$ and $v=t$.
For smaller $t$, [AppendLayer](AppendLayer.lean) appends $t$ copies of
$K+1$ to a full-layer survivor. Each new endpoint contributes at most
one pair at any fixed distance. This accounts for the reserve and
avoids the reinsertion argument in Section 5.
