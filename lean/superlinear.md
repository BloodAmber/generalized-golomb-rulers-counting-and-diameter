# Formal proof guide for Part III

[PowerMarks](PowerMarks.lean) proves both statements for normalized
finite point sets. The hypotheses are $p>1$, $c>0$ and
$f(i)/i^p\to c$. Here $m$ counts gaps, so a ruler has $m+1$ points.
The first point is zero. Reflection is counted separately when it changes
the set.

* `Superlinear.diameter_formula` proves greedy attainment for every
  sufficiently large size.
* `Superlinear.full_layer_count` counts the minimizers on full layers
  and proves a relative error at most $\exp(-a K^p)$ for some $a>0$.
  It verifies positivity of the denominator and the exact product for
  the number of adjacency words. The intermediate theorem
  `relative_enumeration` uses the shifted index $n=K-1$.

[SuperlinearMain](SuperlinearMain.lean) gives the corresponding gap-word
statements and proves the probability bound `strong_probability`.
[StrongEnumeration](StrongEnumeration.lean) accounts for the transfer
to uniform words. The earlier intermediate statements
[`all_sizes_of_rare`](AllSizesReduction.lean) and
[`enumeration_of_rare`](ExactReduction.lean) now have their required
hypotheses discharged.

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
unused pairs at every distance $d\ge T$. The sum of the stationary path masses of candidates failing this
test is at most $\exp(-a n^p)$ uniformly over usable $v$. Candidates
already have the prescribed inventory. [PeakTransfer](PeakTransfer.lean)
bounds the loss on passing to a uniform candidate by
$\exp(O(n\log n))$, absorbed into half the exponent.

For $K=n+1$, a full layer uses $v=f(K)$. For a partial layer above $K$
with positive $t\ge(K+1)f(1)$ take $n=K$ and $v=t$.
For smaller $t$, [AppendLayer](AppendLayer.lean) appends $t$ copies of
$K+1$ to a full-layer survivor. Each new endpoint contributes at most
one pair at any fixed distance. This accounts for the reserve and
gives the direct append construction in Section 5.

## Distance estimates inside the probability argument

[DistanceSlack](DistanceSlack.lean) proves `RulerScaling.distance_slack`.
Write $W=cn^p$. A single $0<e<1$ works for all sufficiently large $n$
and all nonnegative thick layers, with $V=(1+e)W$. It gives

$$
 \operatorname{shortCost}(T,b,u)+eW\le f(T+u),\qquad
 2V+eW\le f(d)\quad(d\ge 2T).
$$

For $0\le u<T$, [ShortWindows](ShortWindows.lean) identifies the exact
count on a legal word with the sum of overlapping scores in $\{0,1\}$,
including the truncated final windows. [ShortMean](ShortMean.lean)
identifies the stationary mean of one full score with
$\operatorname{shortCost}(T,b,u)/M$.

Set $C=V/A$ and $B=\sum_{x\le u}a_x$ over the alphabet.
[TailOrder](TailOrder.lean) bounds the mass of this initial interval
under each transition row by $B/A$. By detailed balance, it also bounds
the conditional mass of possible first letters given the middle letter.
[ShortTriple](ShortTriple.lean) uses this bound to limit the triple
contribution to $BC$. Pairs require $x>u$ and cost at most $(A-B)C$.
[ShortCancellation](ShortCancellation.lean) retains any pointwise
saving for the second letter of such a pair.

For $8u\le n$, take $\lfloor n/2\rfloor<x\le n$. Then the required
second letter $z=T+u-x$ satisfies $1\le z-1\le 3n/4$ for $n\ge8$.
[UpperHalf](UpperHalf.lean) and [BandGrowth](BandGrowth.lean) give
mass at least $\kappa A/4$ on this band, with $\kappa=2^{-p}/4$.
[ShortSaving](ShortSaving.lean) saves the fraction
$\kappa(1-(3/4)^{(p-1)/4})/4$ of $V$. For $8u>n$ the growth lower
bound at $9n/8$ suffices.

[TwoEndings](TwoEndings.lean) proves that at most two possible appended
letters increase the count at a fixed distance. [LongStep](LongStep.lean)
bounds the conditional mean increment given letter $y$ by $2C/H_y$.
[LongBudget](LongBudget.lean) sums this allowance over the whole
prescribed inventory to obtain $2V$. The last letter contributes an
extra nonnegative allowance even though it has no successor.

## Concentration with exact inventory

[WindowBet](WindowBet.lean) evaluates the conditional factors for
opening and closing a three-letter window. [WindowPotential](WindowPotential.lean)
combines them by the arithmetic–geometric mean inequality at each
transition. [WindowTree](WindowTree.lean) sums the resulting weights on
the prefix tree and evaluates the sum of the conditional means over
the inventory. [WindowTail](WindowTail.lean) gives the exponential tail.
This argument allows overlapping windows and uses no mixing assumption.

[LongExponential](LongExponential.lean) and [TiltStep](TiltStep.lean)
give a one-step exponential bound and its iteration on the same
[tree](PrefixTree.lean). [InventoryTail](InventoryTail.lean) applies the
budget only at the selected leaves. [LongBreach](LongBreach.lean) then
bounds the mass for a single long distance.

[FullWindows](FullWindows.lean) loses at most one terminal pair.
[ReserveCost](ReserveCost.lean) absorbs this and the reserve into half
of the strict margin. [FailureWitness](FailureWitness.lean) locates a
violating distance at most the inventory diameter.
[DistanceUnion](DistanceUnion.lean), [DistanceCount](DistanceCount.lean)
and [SingleDistance](SingleDistance.lean) sum the bounds over this
finite range. [ShortReduction](ShortReduction.lean) combines the two
distance regimes.

## Matching lower bound

[SharpRejection](SharpRejection.lean) proves `Sharpness.sharp_rejection`.
For constants $0<a<D$, on all sufficiently large full layers,

$$
 e^{-DK^p}\le1-\frac{\#\text{minimizing point sets}}{\#\text{adjacency words}}\le e^{-aK^p}.
$$

[LowHits](LowHits.lean) proves persistence of directed complementary
pairs. [LowOrder](LowOrder.lean) and [SlotCount](SlotCount.lean) bound
the number of insertions creating such a pair. [SlotBound](SlotBound.lean)
and [InsertionWalk](InsertionWalk.lean) compare the insertion process
with a Bernoulli walk on monotone functions. [FilterLabels](FilterLabels.lean)
removes labels, and [ComplementTail](ComplementTail.lean) gives the finite
probability bound. [LowerRate](LowerRate.lean) applies the growth
estimates to the middle band. The [supplement](../paper/diameter/sharpness.md) explains
this proof and an alternative distributional identity.

Run `python lean/rebuild.py /path/to/mathlib SharpRejection` from the
repository root with the [pinned dependencies](README.md). The audit
includes all transitive local imports and checks the reported axioms.
