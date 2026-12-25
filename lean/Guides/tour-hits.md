# Joint bounds for cyclic hits

[LMGraph.lm_joint_hits](../Probability/Euler/LMGraph.lean) is a finite version of the transfer argument in [Part II, Section 3](../../paper/counting/optimal.md). It counts a joint event in the original sample space. It does not divide by the probability of a single circuit.

At each selected square, pair outgoing slots to incoming slots by a bijection. At every vertex route incoming slots to outgoing slots by a second bijection. Let $\Omega$ be the resulting space of pairs of bijections. Fixed cells form singleton blocks. The distinguished loop roots a single circuit when one occurs.

For a distance $d>0$ and threshold $T$, $E$ consists of experiments reading a single circuit with at least $T$ cyclic starting positions that reach total weight $d$ within $q$ letters. Use $m$ positions, $q\le m$, $r$ paths and degree cutoff $B>0$. Let $z$ count outgoing slots at vertices of indegree less than $B$. Write $W$ for the sum over base paths of lengths $1\le\ell\le q$ with $d$ total weight on the tails of the $\ell$ arcs. Include the final destination. Each internal vertex must have indegree at least $B$, and each path contributes the product of reciprocal indegrees over its $\ell-1$ internal steps.

For $(rq)^2<\min(b^2,B)$ the checked inequality is

$$
 |E|\max(0,T-qz-2qr)^r
 \le |\Omega|\frac{W^r}{(1-(rq)^2/b^2)(1-(rq)^2/B)}.
$$

* [TourHits](../Probability/Paths/TourHits.lean) constructs the finite path set and recovers a path from each surviving hit. [Disjoint](../Probability/Paths/Disjoint.lean) bounds how many disjoint tuples remain.
* [ArcPacking](../Probability/Paths/ArcPacking.lean), [PackingTransfer](../Probability/Paths/PackingTransfer.lean) and [SlotLabels](../Probability/Paths/SlotLabels.lean) embed the tuples into labelled witnesses. Recovering the first positions proves injectivity. An exit after the last letter is included, with no prescribed routing after that exit.
* [TourFiber](../Probability/Euler/TourFiber.lean) and [PathMoment](../Probability/Paths/PathMoment.lean) count extensions of pinned assignments. [PinCost](../Probability/Paths/PinCost.lean) and [TraceWeight](../Probability/Paths/TraceWeight.lean) estimate their falling factorials across the whole tuple. The product of row and column choices is bounded by the cell size via the coordinate swap in [Rectangles](../Probability/Paths/Rectangles.lean).
* [JointHits](../Probability/Paths/JointHits.lean) sums the labelled counts and factors the unrestricted sum over ordered path tuples. The proof uses no independence of overlapping hits.

[LMCounts](../Probability/Euler/LMCounts.lean) proves the exact arc count and both degree formulas for $2\le K$ and $0\le t\le K$. [LMBEST](../Probability/Euler/LMBEST.lean) gives $z\le B^2+B$ for integer cutoffs. It also builds the directed multigraph of any fixed pairing and uses [TourBEST](../Probability/Euler/TourBEST.lean) to count readable routings by the number of spanning in-trees rooted at $K$.

The inequality also holds when there are no readable circuits. To apply it in the asymptotic theorem one must use the actual arc count for $m$, estimate $W$ and $z$, check the single-circuit bound from [CircuitEstimate](../Probability/Circuits/CircuitEstimate.lean) against the error terms and verify the parameter ranges. No strict slack in $W$ is assumed or concluded by this finite theorem.

## From linear counts to a probability bound

[LinearHits](../Probability/Paths/LinearHits.lean) counts each contiguous sum by its starting position. Strict positivity rules out a second length at the same start. Under the adjacent-sum constraint, $d<\lfloor(q+1)/2\rfloor(K+3)$ rules out all lengths greater than $q$. [LinearMoment](../Diameter/Linear/LinearMoment.lean) applies the cyclic estimate at threshold $T=d-1$ to the actual linear gap list read from the circuit and bounds the deleted starts using $z\le B^2+B$, placing $\max(0,d-1-q(B^2+B)-2qr)^r$ on the left-hand side.

[MomentSlack](../Diameter/Linear/MomentSlack.lean) proves the following conditional implication for $d>1$ in that length range. Suppose $0\le\xi\le1$, $W\le(1-\xi)(d-1)$, $2j\le\xi(d-1)$ for $j=q(B^2+B)+2qr$, and both $(rq)^2/b^2$ and $(rq)^2/B$ are at most $1/2$. Then $j<d-1$ and $W\le(1-\xi)(d-1)\le(1-\xi/2)(d-1-j)\le\exp(-\xi/2)(d-1-j)$, while the two loss factors multiply to at most $4$. Therefore the probability of reading a circuit with at least $d-1$ occurrences of $d$ in the linear list is at most $4\exp(-r\xi/2)$. This is a joint probability in the pairing and routing experiment. The estimate on $W$ is discharged below.

## A strict bound on the base path mass

[Intermediate](../Diameter/Linear/Intermediate.lean) proves the same probability bound for $K\ge30$, $d\ge K+4+U$, $0\le\xi\le1/1000$ and $\xi(K+3+U)\le U+1$, with the length and numerical loss conditions above. It has no hypothesis on $W$.

[PathData](../Diameter/Linear/PathData.lean) records each path by its history in reverse order, its last letter and the destination of its last arc. [Backward](../Diameter/Linear/Backward.lean) computes prefix probabilities under uniform sampling of predecessors in the base graph. [MassBound](../Diameter/Linear/MassBound.lean) identifies $W$ with a sum of expectations over the possible initial vertices of this reversed process. There is no normalization by the number of vertices in this sum.

[RecordPacking](../Diameter/Linear/RecordPacking.lean) bounds the score of any history by two. Two matching prefixes of lengths of the same parity must coincide. Otherwise their difference contains an adjacent pair of weight at least $K+3$, exceeding the possible change of the last weight. Once the prefix is fixed, the sum fixes the last letter. Distinct exit destinations contribute at most one in total because each costs the reciprocal of that letter's degree.

* For $2K+4\le d\le2.1K$, [BandGain](../Diameter/Linear/BandGain.lean) uses the band $4K/5\le i<K$. It contains at least $K/6$ vertices, with every directed edge between them present. If the first three reversed letters lie in the band, only a history of length two can match. The resulting saving in $W$ is at least $K/216$. Higher distances only need the bound $2(K+1)$. This proves $W\le(1-1/1000)(d-1)$ throughout the upper range.
* For $d=K+3+u$ with $1\le u\le K$, [SmallScore](../Diameter/Linear/SmallScore.lean) and [LowerRange](../Diameter/Linear/LowerRange.lean) show that the pair contribution is at most $K+2-u$. For old middle letter $i$, the fraction of predecessors with label below $u$ is at most $(u-1)/K$. The extra vertex contributes at most one, giving a triple contribution at most $u$. Hence $W\le K+2$.

## Explicit scales and joint event

[PowerBounds](../Counting/Optimal/PowerBounds.lean) and [ScaledIntermediate](../Counting/Optimal/ScaledIntermediate.lean) use $x=\exp((\log K)/120)$. The quantities $b,U,B$ are the floors of $x^{48},x^{102},x^{45}$, respectively, $r=\lceil x^{20}\rceil$, $q=\lceil50(\log K)^2\rceil$, and $\xi=1/(10x^{18})$. For $K\ge30$, $\log K\ge12\,000\,000$, $t\le K$, $m=K(K+1)/2+t$ and $K+4+U\le d\le20K(\log K)^2$, the joint probability of reading a circuit with at least $d-1$ linear occurrences of $d$ is at most $4/K^{10}$. The deliberately large sufficient threshold allows $(\log K)^2\le x$ using a single term of the exponential series.

In the long range, [LongTail](../Probability/Euler/LongTail.lean) and [LMLong](../Diameter/Linear/LMLong.lean) also evaluate the exit-list tail at threshold $d-1$ for $d>K+1$, which adds $+1$ to the exponent and bounds the routing probability by $\exp(-d+1+(e-1)2M|V|(1+\log K))$. [AllLong](../Diameter/Linear/AllLong.lean) sums the geometric tail from $D>K+1$ at cost $2$, [AveragedLong](../Diameter/Linear/AveragedLong.lean) adds $|V|^2/(M+1)!$ for exceptional multiplicities, and [PolynomialLong](../Diameter/Linear/PolynomialLong.lean) checks that $-D+1+(e-1)2M|V|(1+\log K)\le-4\log K$ for $K\ge4$, $\log K\ge30$, $M=\lceil2\log K\rceil$ and $D\ge20K(\log K)^2$, keeping the joint tail at most $6/K^4$.

[AboveShort](../Counting/Optimal/AboveShort.lean) sums over the intermediate interval and combines the result with this [long-distance estimate](../README.md#long-distances-in-part-ii). The probability of reading a circuit with at least $d-1$ linear occurrences at **any** $d\ge K+4+U$ is at most $7/K^4$ (`joint_above`). Given a readable circuit the probability is at most $14/K^2$ (`conditional_above`). The remaining distances through $K+3+U$ are outside this statement.
