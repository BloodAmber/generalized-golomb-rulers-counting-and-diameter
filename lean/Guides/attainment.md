# From circuits to minimum-diameter LM rulers

This guide covers the lower-bound construction in [Part II](../../paper/counting/optimal.md). For $m=K(K+1)/2+t$ with $0\le t\le K$, use a gap list of length $m$. Its $m+1$ marks are the partial sums starting at zero. The Lean convention counts every contiguous sum with multiplicity. An admissible list is positive and has at most $d-1$ sums equal to $d$ for every positive $d$.

## Checked conclusions

Assume $K\ge30$ and $\log K\ge12\,000\,000$. This threshold simplifies the estimates and is far from optimized.

* [AllDistances](../Counting/Optimal/AllDistances.lean), theorem `LMScale.success_count`, proves that at least $1/(4K^2)$ of the pairing and routing experiments read one circuit satisfying every distance constraint and the stricter bound of at most $d-2$ sums equal to $d$ for every $d\ge K+2$.
* [Attainment](../Counting/Optimal/Attainment.lean), theorem `LMScale.exact_diameter`, proves existence of an admissible gap list minimizing the diameter, with exact value $K(K+1)(K+2)/3+t(K+2)$. The result for every size is already attributed to [Williams](https://doi.org/10.5281/zenodo.24362078). Our argument for large sizes also controls the number of successful experiments.
* [CountingMinima](../Counting/Optimal/CountingMinima.lean) defines `LMScale.spacious`, the finite set of minimizing gap lists with at most $d-2$ sums equal to $d$ for every $d\ge K+2$. Write $S$ for its cardinality and $G$ for the total number of distinct **oriented** minimizing lists. For a map $f$ write $W(f)=\prod_z |f^{-1}(z)|!$. Theorem `LMScale.count_spacious` proves

$$
 W(\mathrm{col})\,W(\mathrm{src})
 \le 4 K^2 S\,W(\mathrm{outColor})\,W(\mathrm{inColor}),
$$

and theorem `LMScale.count_minima` deduces the same inequality with $G$ in place of $S$ since $S\le G$.

Here col specifies the block of an incoming slot, src the source of an outgoing slot, outColor the source and block together, and inColor the destination and block together. [TourFiber](../Probability/Euler/TourFiber.lean) computes the number of experiments and the exact number reading any given readable word. The proof checks the root condition and injectivity of the map from words to gap lists. [ExactRuler](../Foundations/ExactRuler.lean) identifies the good lists with all minimizing gap lists once attainment is known, and proves that there are no duplicates. Reflection still has to be factored out when counting equivalence classes.

## Short-distance proof

Both the current manuscript and Lean use switching bounds for the short tails, now targeting the stricter threshold $d-1$ for failure at every $d\ge K+3$.

1. [TinyCount](../Diameter/Linear/TinyCount.lean) handles $1\le d\le K+2$ using exact vertex degrees, proving strictly fewer than $\min(d,K+1)$ sums equal to $d$. This gives at most $d-1$ for $1\le d\le K+1$ and at most $K=(K+2)-2$ for $d=K+2$. For $d=K+3+u$ with $0\le u\le U$, [Frozen](../Diameter/Linear/Frozen.lean) proves that each affected edge has a singleton block. Four letters already weigh too much. Any contributing pair $(i,j)$ satisfies $i+j=K+1+u$ with $1\le i,j\le K+1$, so $\max(1,u)\le i\le K+1$ and at most $K+2-\max(1,u)$ pairs can contribute. Reaching at least $d-1=K+2+u$ sums therefore requires at least $(K+2+u)-(K+2-\max(1,u))=\max(1,2u)$ triple hits.
2. [TripleSlots](../Diameter/Linear/TripleSlots.lean) considers incoming arcs with first label less than $u$. Each has at most one target outgoing arc for the prescribed triple sum. Lemma `eligible_size` bounds the number of eligible inputs by $\max(0,u-1)^2$, and `triple_mean` bounds the sum of reciprocal middle degrees over eligible inputs by $u$ for $1\le u\le K$.
3. [MatchSwitch](../Probability/Paths/MatchSwitch.lean) exchanges the images of a hit and another input of its color. The image permutation and marked hit determine the other input. The exchange can destroy at most two hits, or at most one if the second input is ineligible. [MatchPowers](../Probability/Paths/MatchPowers.lean) and [MatchBounds](../Probability/Paths/MatchBounds.lean) iterate the resulting counting inequalities without independent-hit assumptions.
4. [ShortTail](../Diameter/Linear/ShortTail.lean) bounds `overload u`, the event of at least $\max(1,2u)$ triple hits. Using $\max(1,2u)\ge2u$, `dense_tail` gives $\exp(-u/12)$ for $1\le u\le K$. For $4u\le K$, `sparse_tail` handles $u\in\{0,1,2\}$ immediately because $\max(0,u-1)^2<\max(1,2u)$ makes the event empty. For $u\ge3$, discarding the new vertex as a middle letter removes at most $u-1$ hits, leaving at least $2u-(u-1)=u+1\ge4$ required hits among at most $u^2$ ordinary candidates, each with at least $K/2$ alternative ineligible slots. Four exchanges give $(2u^2/K)^4$.
5. [ShortEvent](../Diameter/Linear/ShortEvent.lean) transfers the bound to `fails (K+3+u)` in the experiment. [ScaledShort](../Counting/Optimal/ScaledShort.lean) applies `sparse_tail` for $u\le x$ and `dense_tail` for $u>x$, bounding the joint probability at each such distance by $1/(K^3(U+1))$. Summing over $0\le u\le U$ and adding the [intermediate and long ranges](tour-hits.md) gives at most $2/K^3$. The [single-circuit lower bound](../Probability/Circuits/AllLayers.lean) leaves at least $1/(4K^2)$ successful experiments.

## Counting all minimizers

[CountLayer](../Counting/Optimal/CountLayer.lean), theorem `LMScale.optimal_count`, proves that for all sufficiently large natural numbers $m$, the set of reflection classes of minimizing gap lists is finite and nonempty. Its cardinality $E$ satisfies

$$
\left|\log E-\frac m2(\log(2m)-1)\right|\le120m^{37/40}.
$$

The predicate defining this set quantifies over all valid lists of length $m$. The proof of `identify` equates the set to a finite image of the accepted words. [Reflection](../Counting/Optimal/Reflection.lean) identifies a list with its reversal by taking their unordered pair. A palindrome gives a singleton. The proof only uses a factor of at most two.

Here is how the errors enter. Put $x=K^{1/120}$, $b=\lfloor x^{48}\rfloor$ and $U=\lfloor x^{102}\rfloor$.

* [BlockInterior](../Counting/Optimal/BlockInterior.lean) bounds the number of arcs outside full squares by $(K+1)(U+4b+3)$. [FactorialLog](../Counting/Optimal/FactorialLog.lean) and [BlockCredit](../Counting/Optimal/BlockCredit.lean) distribute each log factorial over its fiber. Each full-square arc contributes at least $1-2(1+\log b)/b$ to the difference of the three block log products.
* [RowEntropy](../Counting/Optimal/RowEntropy.lean) bounds the log of the reference denominator minus $\log W(\mathrm{src})$ by $m+4K+3$. The term $m$ cancels against the full-square estimate after the exterior loss is charged. [EntropyGap](../Counting/Optimal/EntropyGap.lean), theorem `LMScale.spacious_entropy`, proves that for any natural number $z$ with $|\mathrm{spacious}(K,t)|\le 2z$, we have $z>0$ and the log denominator exceeds $\log z$ by at most $40x^{222}$. In particular `LMScale.entropy_gap` proves that the log denominator exceeds $\log E$ by between zero and $40x^{222}$, and the same lower bound already holds for the reflection classes of spacious minimizers.
* [MainTerm](../Counting/Optimal/MainTerm.lean) bounds the difference between the log denominator and the main term in absolute value by $10K(\log K+1)$. The last step uses $x^{222}=(K^2)^{37/40}\le 2m^{37/40}$. The layer decomposition covers every $m$, including triangular numbers.

## Normalized point sets

[PointCount](../Counting/Optimal/PointCount.lean), theorem `Marks.optimal_ruler_count`, gives the same count and error for finite subsets of the natural numbers of size $m+1$ whose least element is zero. This is the translation convention for integer rulers. [PointLists](../Foundations/PointLists.lean) sorts out the correspondence by recovering positive gaps from a strictly increasing list. Its `differences` function pairs each mark with every later mark. The resulting list equals the contiguous sums, including multiplicity. [PointSets](../Foundations/PointSets.lean) checks the diameter and optimization predicates. Reflection sends $z$ to $D-z$ for diameter $D$. The image of each unordered pair of gap lists is precisely the corresponding point-set orbit, and distinct orbits have distinct images.

## Discrete windows

[OptimalWindow](../Probability/Windows/OptimalWindow.lean) applies the entropy gap to any nonempty set of attaining words covering all reflection classes. In particular one may select a single orientation per class. For $2r\le m$ and $s\ge1$ the mean conditional TV distance to the stationary discrete reference chain is at most

$$
\frac{s}{m-r+1}+\sqrt{80(r+s)/K^{3/20}}+(3/4)^{\lfloor s/2\rfloor}.
$$

[WindowLimit](../Probability/Windows/WindowLimit.lean), theorem `LMScale.growing_window`, proves convergence to zero along sequences with $K\to\infty$, $s\to\infty$ and $r,s=o(K^{3/20})$. The average assigns error one to starts earlier than $s$ and conditions on the prefix through position $i-s$ at later starts (zero-based indexing). The [integral comparison](rounding.md) transfers this result to the rounded continuous chain. [PastWindow](../Probability/Markov/PastWindow.lean) bounds the actual joint TV with the prefix by this average. [PastLimit](../Probability/Windows/PastLimit.lean) takes the limit for arbitrary choices of representatives.
