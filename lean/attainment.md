# From circuits to minimum-diameter LM rulers

This guide covers the lower-bound construction in [Part II](../optimal.md). For $m=K(K+1)/2+t$ with $0\le t\le K$, use a gap list of length $m$. Its $m+1$ marks are the partial sums starting at zero. The Lean convention counts every contiguous sum with multiplicity. An admissible list is positive and has at most $d-1$ sums equal to $d$ for every positive $d$.

## Checked conclusions

Assume $K\ge30$ and $\log K\ge12\,000\,000$. This threshold simplifies the estimates and is far from optimized.

* [AllDistances](AllDistances.lean), theorem `LMScale.success_count`, proves that at least $1/(4K^2)$ of the pairing and routing experiments read one circuit satisfying every distance constraint.
* [Attainment](Attainment.lean), theorem `LMScale.exact_diameter`, proves existence of an admissible gap list minimizing the diameter, with exact value $K(K+1)(K+2)/3+t(K+2)$. The result for every size is already attributed to [Williams](https://doi.org/10.5281/zenodo.24362078). Our argument for large sizes also controls the number of successful experiments.
* [CountingMinima](CountingMinima.lean), theorem `LMScale.count_minima`, gives a finite lower bound on distinct **oriented** minimizing lists. Write $G$ for their number. For a map $f$ write $W(f)=\prod_z |f^{-1}(z)|!$. Then

$$
 W(\mathrm{col})\,W(\mathrm{src})
 \le 4 K^2 G\,W(\mathrm{outColor})\,W(\mathrm{inColor}).
$$

Here col specifies the block of an incoming slot, src the source of an outgoing slot, outColor the source and block together, and inColor the destination and block together. [TourFiber](TourFiber.lean) computes the number of experiments and the exact number reading any given readable word. The proof checks the root condition and injectivity of the map from words to gap lists. [ExactRuler](ExactRuler.lean) identifies the good lists with all minimizing gap lists once attainment is known, and proves that there are no duplicates. Reflection still has to be factored out when counting equivalence classes.

## Short-distance proof

The Lean proof uses a switching argument for the tails in place of the generating function in the manuscript.

1. [TinyCount](TinyCount.lean) handles $1\le d\le K+2$ using the exact vertex degrees. For $d=K+3+u$ with $0\le u\le U$, [Frozen](Frozen.lean) proves that each affected edge has a singleton block. Four letters already weigh too much. At most $K+2-u$ pairs can contribute. A violation therefore requires at least $2u+1$ triple hits.
2. [TripleSlots](TripleSlots.lean) considers incoming arcs with first label less than $u$. Each has at most one target outgoing arc for the prescribed triple sum. The sum of reciprocal middle degrees over eligible inputs is at most $u$ for $1\le u\le K$.
3. [MatchSwitch](MatchSwitch.lean) exchanges the images of a hit and another input of its color. The image permutation and marked hit determine the other input. The exchange can destroy at most two hits, or at most one if the second input is ineligible. [MatchPowers](MatchPowers.lean) and [MatchBounds](MatchBounds.lean) iterate the resulting counting inequalities without independent-hit assumptions.
4. [ShortTail](ShortTail.lean) gives $\exp(-u/12)$ for $1\le u\le K$. For $4u\le K$, discard the new vertex as a middle letter. This removes at most $u-1$ hits for positive $u$, leaving at least $u+2$ required hits among at most $u^2$ candidates. Each has at least $K/2$ alternative ineligible slots. Four exchanges give $(2u^2/K)^4$ for $u\ge2$. The event is empty for $u=0,1$.
5. [ShortEvent](ShortEvent.lean) transfers the bound to the experiment. [ScaledShort](ScaledShort.lean) bounds the joint probability at each such distance by $1/(K^3(U+1))$. Summing and adding the [intermediate and long ranges](tour-hits.md) gives at most $2/K^3$. The [single-circuit lower bound](AllLayers.lean) leaves enough successful experiments.

This argument proves a finite counting inequality. The asymptotic estimates of its products, the match to the upper bound, and the growing-window limit require additional work.
