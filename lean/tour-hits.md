# Joint bounds for cyclic hits

[LMGraph.lm_joint_hits](LMGraph.lean) is a finite version of the transfer argument in [Part II, Section 3](../optimal.md). It counts a joint event in the original sample space. It does not divide by the probability of a single circuit.

At each selected square, pair outgoing slots to incoming slots by a bijection. At every vertex route incoming slots to outgoing slots by a second bijection. Let $\Omega$ be the resulting space of pairs of bijections. Fixed cells form singleton blocks. The distinguished loop roots a single circuit when one occurs.

For a distance $d>0$, $E$ consists of experiments reading a single circuit with at least $d$ cyclic starting positions that reach total weight $d$ within $q$ letters. Use $m$ positions, $q\le m$, $r$ paths and degree cutoff $B>0$. Let $z$ count outgoing slots at vertices of indegree less than $B$. Write $W$ for the sum over base paths of lengths $1\le\ell\le q$ with $d$ total weight on the tails of the $\ell$ arcs. Include the final destination. Each internal vertex must have indegree at least $B$, and each path contributes the product of reciprocal indegrees over its $\ell-1$ internal steps.

For $(rq)^2<\min(b^2,B)$ the checked inequality is

$$
 |E|\max(0,d-qz-2qr)^r
 \le |\Omega|\frac{W^r}{(1-(rq)^2/b^2)(1-(rq)^2/B)}.
$$

* [TourHits](TourHits.lean) constructs the finite path set and recovers a path from each surviving hit. [Disjoint](Disjoint.lean) bounds how many disjoint tuples remain.
* [ArcPacking](ArcPacking.lean), [PackingTransfer](PackingTransfer.lean) and [SlotLabels](SlotLabels.lean) embed the tuples into labelled witnesses. Recovering the first positions proves injectivity. An exit after the last letter is included, with no prescribed routing after that exit.
* [TourFiber](TourFiber.lean) and [PathMoment](PathMoment.lean) count extensions of pinned assignments. [PinCost](PinCost.lean) and [TraceWeight](TraceWeight.lean) estimate their falling factorials across the whole tuple. The product of row and column choices is bounded by the cell size via the coordinate swap in [Rectangles](Rectangles.lean).
* [JointHits](JointHits.lean) sums the labelled counts and factors the unrestricted sum over ordered path tuples. The proof uses no independence of overlapping hits.

[LMCounts](LMCounts.lean) proves the exact arc count and both degree formulas for $2\le K$ and $0\le t\le K$. [LMBEST](LMBEST.lean) gives $z\le B^2+B$ for integer cutoffs. It also builds the directed multigraph of any fixed pairing and uses [TourBEST](TourBEST.lean) to count readable routings by the number of spanning in-trees rooted at $K$.

The inequality also holds when there are no readable circuits. To apply it in the asymptotic theorem one must use the actual arc count for $m$, estimate $W$ and $z$, check the single-circuit bound from [CircuitEstimate](CircuitEstimate.lean) against the error terms and verify the parameter ranges. No strict slack in $W$ is assumed or concluded by this finite theorem.
