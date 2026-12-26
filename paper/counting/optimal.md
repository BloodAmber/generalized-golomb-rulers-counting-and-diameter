# Entropy at the exact minimum diameter

Companion to [Counting linear-multiplicity rulers](interval-rulers.md). Research draft, revised 26 December 2026. AI-generated mathematical work, not peer reviewed.

[Lean proof of the count](../../lean/Counting/Optimal/PointCount.lean) · [Random-start TV limit](../../lean/Probability/Windows/OrientationRule.lean) · [Joint TV with a distant prefix](../../lean/Probability/Windows/PastLimit.lean) · [Counting proof guide](../../lean/Guides/attainment.md) · [Integral comparison](../../lean/Guides/rounding.md)

## Result and scope

The [truncation theorem](relative-transfer.md) uses the count below to give an asymptotic equivalent by a shorter recurrence.

An LM ruler is a finite set of integers in which each positive difference $d$ has at most $d-1$ representations. Write $L(n)$ for the minimum diameter of an $n$-mark LM ruler and $E(n)$ for the number attaining that diameter up to translation and reflection. This is the fixed-size interpretation of the second counting question in [Gupta and O'Bryant, Section 7, Problem 5](https://arxiv.org/abs/2605.14229v2).

**Theorem 3.** With $m=n-1\to\infty$,

$$
 \log E(n)=\frac m2(\log(2m)-1)+O(m^{37/40}).
$$

Moreover the local gap law of Theorem 2 of the companion holds for uniform diameter minimizers, with normalization $\sqrt{2m}$, even if one chooses a representative orientation arbitrarily for each reflection class.

The error bound concerns the logarithm of $E(n)$. The proof constructs exponentially many rulers attaining the greedy diameter for every sufficiently large $n$. The [exact diameter result of Williams](https://doi.org/10.5281/zenodo.24362078) treats every size. See also the [Lean archive by Ivers](https://doi.org/10.5281/zenodo.25140821) for Problem 7. We have not independently rebuilt that archive. Our large-size counting argument does not use either external proof.

Write $m=K(K+1)/2+t$, $0\le t\le K$. The cheapest possible gap inventory consists of $i$ copies of $i+1$ for $1\le i\le K$, then $t$ copies of $K+2$. Indeed each single gap uses one representation of its own length. Its cost is

$$
 D=K(K+1)(K+2)/3+t(K+2).
$$

We prove attainment at the same time as a lower bound on the number of minimizing words. For the upper bound we use a reference chain on letters. This gives an explicit error term and supplies the relative entropy estimate for the window theorem.

## 1. Balanced graph and random circuits

Use letters $i$ of weight $w(i)=i+1$. On $1,\ldots,K$ include each arc $i\to j$ with $i+j>K$, loops included. If $t>0$, introduce letter $v=K+1$ and replace each of the $t$ arcs

$$
 i\to K+1-i,\qquad 1\le i\le t,
$$

by $i\to v\to K+1-i$. The graph is simple as a directed graph, with equal indegree and outdegree $b_i=i$ at every old vertex and $b_v=t$ when present. There are $m$ arcs. Adjacent weights sum to at least $K+3$.


**Randomizing the arc counts.** The simple graph will serve as the *base graph*. To recover the entropy lost by prescribing every adjacent pair exactly once, put $U=\lfloor K^{17/20}\rfloor$ and $b=\lfloor K^{2/5}\rfloor$. Partition the old rows and columns into consecutive blocks of size $b$, leaving incomplete blocks alone. Randomize a full square of blocks only when every cell $(i,j)$ has

$$
 U<i,j<K,\qquad i+j>K+1+U.
$$

All other cells stay fixed. In each selected square give each row $b$ outgoing slots and each column $b$ incoming slots, and match the $b^2$ slots on the two sides by a uniform bijection, independently between squares. Let $A_{ij}$ count arcs, distinguished by labels when doing probability calculations. Both degrees and the adjacent weight lower bound are unchanged. The loop at $K$ remains unique. If there are $p$ selected squares, $pb^2=m-o(m)$, since only $O(K(U+b+1))$ base arcs are outside the squares.

**Pairings, routings and the root.** At each vertex independently choose a bijection from its incoming to its outgoing slots. Following the pairing and routing gives a permutation of the outgoing slots. We require a single circuit and start at the distinguished loop. [The determinant calculation](../../lean/README.md#single-circuit-probability) averages the rooted tree count over the square pairings. The full and partial layer formulas in [AllLayers](../../lean/Probability/Circuits/AllLayers.lean) imply a probability of at least $1/(2K^2)$ for a readable circuit. This bound is for the full experiment. All bounds on violations below are joint bounds including readability.

## 2. Short sums

Take $K\ge30$ and $\log K\ge12\,000\,000$. To reserve room for one extra representation at every distance from the largest permitted gap onward, we tighten the required upper bound to at most $d-2$ representations for every $d\ge K+2$, while keeping the usual bound $d-1$ for $1\le d\le K+1$.

For $1\le d\le K+2$, adjacent weights sum to at least $K+3$, so only single gaps can equal $d$. The exact vertex outdegrees give at most $d-1$ occurrences for $1\le d\le K+1$ and at most $t\le K=(K+2)-2$ occurrences at $d=K+2$, recorded as strictly fewer than $\min(d,K+1)$ in [TinyCount](../../lean/Diameter/Linear/TinyCount.lean).

For $d=K+3+u$ with $0\le u\le U$, failing the tightened bound means reaching at least $d-1=K+2+u$ representations. Four or more letters already weigh at least $2(K+3)>K+3+u$, and every contributing pair or triple uses only frozen arcs outside the randomized squares. A contributing pair $(i,j)$ satisfies $i+j=K+1+u$ with $1\le i,j\le K+1$, which forces $\max(1,u)\le i\le K+1$ and uniquely determines $j$, so at most $K+2-\max(1,u)$ pairs contribute. Failure therefore requires at least $(K+2+u)-(K+2-\max(1,u))=\max(1,2u)$ triple hits.

Eligible incoming arcs for a triple have first label below $u$, so there are at most $\max(0,u-1)^2$ of them. Since $\max(0,u-1)^2<\max(1,2u)$ for $u\in\{0,1,2\}$, the failure event is empty for those three values. Swapping images of two inputs gives forward and reverse switch counts in which the number of hits changes by at most two, accounted for in [MatchSwitch](../../lean/Probability/Paths/MatchSwitch.lean). Put $x=K^{1/120}$. For $u\le x$ we have $4u\le K$, and discarding the at most $u-1$ eligible arcs with middle vertex $K+1$ leaves at least $2u-(u-1)=u+1\ge4$ required hits among at most $u^2$ ordinary arcs for $u\ge3$. Each ordinary arc has at least $K/2$ ineligible alternatives, so four switches yield probability at most $(2u^2/K)^4$. For $u>x$ we have $1\le u\le K$, the sum of reciprocal middle degrees over eligible inputs is at most $u$, and the dense switching bound at level $\max(1,2u)\ge2u$ gives $\exp(-u/12)$. [ScaledShort](../../lean/Counting/Optimal/ScaledShort.lean) bounds both regimes by $1/(K^3(U+1))$ at each distance.

## 3. Intermediate sums via disjoint paths

Let $1\le q\le m$ be the maximum path length, $r\ge1$ the number of selected paths, $B>0$ the degree cutoff and $z$ the number of outgoing slots at vertices of degree below $B$. For $d>0$, sum over [base paths](../../lean/Probability/Paths/TourHits.lean) with $1\le\ell\le q$ arcs whose $\ell$ tails have total weight $d$. Include the final destination. Every internal vertex must have degree at least $B$. Write $W$ for the sum of the products of reciprocal degrees over the $\ell-1$ internal steps, with repetitions counted.

Consider the joint event that a single circuit is read and at least $d-1$ cyclic starts reach weight $d$ within $q$ letters. Selecting paths in order leaves at least $\max(0,d-1-qz-2qr)$ eligible starts per selection. The term $qz$ excludes paths meeting a low-degree internal vertex. Each previous path excludes at most $2q$ starts by overlap. Exposing the disjoint paths costs falling factorials across the entire tuple for both pairings and routings. If $(rq)^2<\min(b^2,B)$ and $d-1>qz+2qr$, the [joint probability](../../lean/Probability/Euler/LMGraph.lean) is at most

$$
\frac{W^r}{(d-1-qz-2qr)^r(1-(rq)^2/b^2)(1-(rq)^2/B)}.
$$

For $K+4+U\le d\le20K(\log K)^2$ take $x=K^{1/120}$ and

$$
 q=\lceil50(\log K)^2\rceil,\quad r=\lceil x^{20}\rceil,\quad
 B=\lfloor x^{45}\rfloor,\quad \xi=1/(10x^{18}).
$$

The [mass estimate](../../lean/Diameter/Linear/Intermediate.lean) gives $W\le(1-\xi)(d-1)$ by reversing the base walk. The [scale bounds](../../lean/Counting/Optimal/ScaledIntermediate.lean) give $q\le m$, $d<\lfloor(q+1)/2\rfloor(K+3)$ and $2j\le\xi(d-1)$ where $j=q(B^2+B)+2qr$. Thus longer paths cannot hit $d$, and $z\le B^2+B$ implies $j<d-1$ and

$$
 W\le(1-\xi)(d-1)\le\left(1-\frac\xi2\right)(d-1-j)\le e^{-\xi/2}(d-1-j).
$$

Both loss fractions $(rq)^2/b^2$ and $(rq)^2/B$ are at most $1/2$. Since every linear hit also counts cyclically, the joint probability of a readable circuit and at least $d-1$ linear occurrences at $d$ is at most $4\exp(-r\xi/2)\le4/K^{10}$.

## 4. Long sums via random exit lists

Let $V$ be the vertex set. Fix a pairing with all arc multiplicities at most $M$. For $d>K+1$, evaluating the [exit-list injection](../../lean/Diameter/Linear/LMLong.lean) at threshold $d-1$ replaces $-d$ by $-(d-1)=-d+1$ and bounds the probability over routings of both reading a single circuit and having at least $d-1$ linear occurrences at $d$ by

$$
\exp(-d+1+(e-1)2M|V|(1+\log K)).
$$

Summing the geometric tail from $D>K+1$ costs a factor $1/(1-e^{-1})<2$. Averaging over pairings and bounding the exceptional multiplicities gives the [joint tail bound](../../lean/Diameter/Linear/AveragedLong.lean)

$$
 |V|^2/(M+1)!+2\exp(-D+1+(e-1)2M|V|(1+\log K)).
$$

With $M=\lceil2\log K\rceil$ and $D=\lfloor20K(\log K)^2\rfloor+1$, the exponent still satisfies $-D+1+(e-1)2M|V|(1+\log K)\le-4\log K$ for $K\ge4$ and $\log K\ge30$, so this tail is [at most $6/K^4$](../../lean/Diameter/Linear/PolynomialLong.lean). [AboveShort](../../lean/Counting/Optimal/AboveShort.lean) combines both ranges above $K+3+U$ at cost at most $7/K^4$. Summing all failure probabilities for $d\ge K+3$ costs at most $2/K^3$. Subtraction from the circuit bound gives [success probability at least $1/(4K^2)$](../../lean/Counting/Optimal/AllDistances.lean) for reading a circuit that satisfies the LM bound at every distance and has at most $d-2$ representations at every $d\ge K+2$.

## 5. Count

Write $W(h)=\prod_z|h^{-1}(z)|!$ for a map between finite sets. There are $W(\mathrm{col})W(\mathrm{src})$ experiments. Call an oriented minimizing gap list *spacious* if it has at most $d-2$ representations at every distance $d\ge K+2$. Every successful experiment reads an oriented spacious word, which fixes the sequence of sources and destinations and thus the block at each position. [TourFiber](../../lean/Probability/Euler/TourFiber.lean) counts its preimages as $W(\mathrm{outColor})W(\mathrm{inColor})$, where each color records the vertex and block on that side. Consequently [CountingMinima](../../lean/Counting/Optimal/CountingMinima.lean) bounds the number of oriented spacious words, and hence also the number of all oriented minimizing words, below by the ratio of these products divided by $4K^2$. Passing to reflection classes loses at most another factor two.

The [entropy calculation](../../lean/Guides/attainment.md#counting-all-minimizers) charges the exterior arcs separately. The full squares contribute at least $1-2(1+\log b)/b$ per arc to the log product difference. This cancels the leading loss in the row estimate. The reference chain starts uniformly and chooses successors of $i$ uniformly from $[\max(1,K-i),K+1]$. [RulerEntropy.likelihood](../../lean/Counting/Optimal/RulerEntropy.lean) bounds the probability of every attaining word below by the reciprocal of a common denominator. [EntropyGap](../../lean/Counting/Optimal/EntropyGap.lean) proves that for any count $z$ with at least half as many elements as the oriented spacious subfamily, in particular both for the reflection classes of spacious minimizers and for $z=E(n)$, the log of this denominator exceeds $\log z$ by at most $40K^{37/20}$. [PointCount](../../lean/Counting/Optimal/PointCount.lean) converts the resulting estimate to the stated point-set count, with absolute logarithmic error at most $120m^{37/40}$. The [empirical theorem](../statistics/empirical.md) proves the fixed-test assertion for each choice of orientation.

## 6. A growing window in total variation

The error term yields more than the fixed-window limit. Use the stationary continuous chain $(Y_j)$ of Theorem 2. Choose a uniform minimizing class with any fixed orientation rule, and write its letters as $X_j$ (gap minus one). Independently choose a uniform start $I$ in $[1,m-r+1]$.

**Theorem 4.** For $1\le r=o(m^{3/40})$, the total variation distance between the following two laws tends to zero.

* $(I,X_I,\ldots,X_{I+r-1})$,
* $(I,\lceil(K+1)Y_1\rceil,\ldots,\lceil(K+1)Y_r\rceil)$ with $I$ independent of the chain.

In fact the same conclusion holds if the prefix ending $\lceil C\log m\rceil$ steps before the window is included on both sides, drawn jointly with $I$ as in the ruler experiment and independently of the comparison chain. Here $C>0$ is any fixed constant. Take an empty prefix when necessary. Thus even the conditional window law given this distant past is close on average.

**Proof.** Denote the word law by $\mu$ and the upper-bound chain from Section 5 by $Q$, with successors uniform on $[\max(1,K-i),K+1]$. The pointwise probability bound and Theorem 3 give the relative entropy estimate

$$
 D_{\mathrm{KL}}(\mu\Vert Q)=\mathbb E_\mu[-\log Q(X)]-\log E(n)=O(m^{37/40}).
$$

Let $e_j$ be the expected relative entropy of the conditional law of letter $j$ given its past against the corresponding transition of $Q$ (initial law at $j=1$). By the chain rule the $e_j$ sum to this bound. Put $s=\lceil C\log m\rceil$. Ignore the first $s+1$ starts at cost $O((s+1)/m)$. For each other start $i$, condition on letters through $i-s$, and compare the following $s+r-1$ steps to a fresh run of $Q$ from the current letter. Their expected conditional relative entropy is $\sum_{j=i-s+1}^{i+r-1}e_j$. Averaging over starts counts each term at most $r+s$ times. Pinsker's inequality, Jensen's inequality and projection to the last $r$ letters bound the average total variation error by

$$
 O\left(\sqrt{(r+s)m^{-3/40}}\right).
$$

The reference chain has a two-step minorization of mass $1/4$. [Mixing](../../lean/Probability/Markov/Mixing.lean) bounds the remaining error from the initial state by $(3/4)^{\lfloor s/2\rfloor}$. To compare stationary paths with the rounded continuous law, retain the edges whose full bin rectangles lie in the allowed triangle. On such paths the iterated continuous integral dominates the discrete path mass. The discarded boundary paths and the single-letter case give [total variation at most $6r/(K+1)$](../../lean/Guides/rounding.md). [OrientationRule](../../lean/Probability/Windows/OrientationRule.lean) transfers the averaged conditional estimate and the random-start window limit to point sets and arbitrary representatives.

For a start $i$ indexed from one, retain the prefix of length $\max(0,i-s)$. The two experiments give each start and prefix the same probability. On a positive-mass prefix, factor this common weight out of the absolute differences in the TV sum. The remaining sum is the conditional window TV against the rounded target. On a zero-mass prefix all continuation weights vanish by nonnegativity. For $i\le s$ the whole contribution at this start is at most $1/(m-r+1)$. [PastWindow](../../lean/Probability/Markov/PastWindow.lean) proves this bound for the joint law on triples of starts, prefixes and windows. [PastLimit](../../lean/Probability/Windows/PastLimit.lean) proves that its total variation distance to the comparison law tends to zero. $\square$

The [earlier proof](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/optimal.md) includes alternative arguments using regularity events and a stepwise coupling. The present proof uses the averaged determinant and the whole-path integral comparison.

## 7. Exact factorization at the first unsaturated distance

Consider any finite inventory of positive integer gaps with multiplicities $b_j$. Fix a positive integer $T$ and choose a word uniformly among distinct permutations whose adjacent sums are at least $T$. Assume this family is nonempty. No bound on the largest gap is needed. For $1\le i\le\lfloor T/2\rfloor$ put $h=T-i$. Let $P_i$ count adjacent pairs $(i,h)$ and $Q_i$ count $(h,i)$ in linear order. If $2i=T$ these are the same count.

**Bidirectional independence theorem.** The vectors $(P_i,Q_i)$ are mutually independent over distinct $i$. More precisely, for any subset $I$ of the indices and arbitrary real functions $f_i$,

$$
 \mathbb E\prod_{i\in I} f_i(P_i,Q_i)
 =\prod_{i\in I}\mathbb E f_i(P_i,Q_i).
$$

The [formal statement](../../lean/Counting/Complements/StageLaw.lean) uses a sorted list to specify the inventory. Within one vector, dependence matters. For the inventory consisting of one $1$ and one $2$ with $T=3$, the two possible vectors are $(1,0)$ and $(0,1)$, equally likely.

Let $M_T$ count all nonempty contiguous segments of sum $T$. A segment of length at least three exceeds $T$ by positivity and the adjacency rule. Hence for every real $z$,

$$
 \mathbb E z^{M_T}
 = z^{b_T}\prod_{1\le i\le\lfloor T/2\rfloor}
 \mathbb E z^{P_i+\mathbf 1_{2i<T}Q_i}.
$$

See the [distance decomposition](../../lean/Counting/Complements/StageDistance.lean) and the [product with explicit factors](../../lean/Counting/Complements/StageGenerating.lean). We give a finite computation of each factor below.

### Uniform insertion

Label each copy separately. Start with the letters at least $T$ in any fixed insertion order. Process stages $i=1,\ldots,\lfloor T/2\rfloor$ in order. At stage $i$ insert all copies of $h=T-i$, then all copies of $i$ if $2i<T$. Fix the order of copies within each type. Call a letter high if twice its value is at least $T$. An insertion slot is a gap between letters or one of the ends, with one slot for the empty word.

At each insertion the new letter is compatible with every high letter already present and incompatible with every low letter already present. Indeed, when inserting $h$ all previous low letters are smaller than $i$. When inserting a low $i$ all previous highs are at least $h$, and every pair of lows is incompatible. Thus the available slots are exactly those touching no low letter. Each low blocks two slots, and these blocked sets are disjoint. The number $D$ of available slots equals the current length plus one minus twice the number of lows. It depends only on the inventory inserted so far.

Choose uniformly among the $D$ slots. Deleting the latest insertion from any admissible labelled word leaves an admissible word since its two neighbours, when present, are high. This gives a unique history for every admissible labelled word, all with the same probability. Erasing labels gives the uniform law since every ordinary word has exactly $\prod_j b_j!$ labellings. Lean verifies the [stage order](../../lean/Counting/Complements/StageOrder.lean) and [change of measure](../../lean/Counting/Complements/StageLabels.lean).

### The local factors

For a noncentral stage let $p,q$ be the current counts of $(i,h),(h,i)$ and let $s$ count $(h,h)$. Initially all three vanish. Write $B$ for the number of copies of $h$ already inserted. During this stage a low neighbour of an $h$ must equal $i$, by the adjacency bound and the insertion order. Among the available slots, $B-q$ have left neighbour $h$, $B-p$ have right neighbour $h$, and $s$ have both. End slots have a missing neighbour on one side. The numbers of slots with the four possible flags $(u,v)$ for left and right neighbours equal to $h$ are

$$
 c_{11}=s,\quad c_{10}=B-q-s,\quad c_{01}=B-p-s,\quad
 c_{00}=D-2B+p+q+s.
$$

Select flags with probabilities $c_{uv}/D$. For a high insertion the updated state is $(p,q,s+u+v-uv)$. For a low insertion it is $(p+v,q+u,s-uv)$. In both cases the subtraction removes the old pair when both flags are set. The [local action](../../lean/Counting/Complements/StageAction.lean) and [branch average](../../lean/Counting/Complements/StageBranch.lean) count all four possibilities, including overlaps. For the central stage $h=i$ there are only high insertions. Every slot touching an $i$ is available, since a low next to $i$ would violate the bound. The common count $s$ increases by one with probability $(2B-s)/D$ and otherwise stays fixed. See [the central step](../../lean/Counting/Complements/StageCenter.lean).

These probabilities depend only on the current stage state and deterministic counts. Therefore the conditional law of the final pair of counts given the entire past before this stage is constant. Each noncentral pair contains a low and can never be split by a later insertion. No later letter can create another pair of these types. The central stage is last. Iterated conditioning now proves independence. The auxiliary count of $(h,h)$ for $2i<T$ may change later. To retain it, let $Z_i$ count these pairs immediately after stage $i$. Equivalently, delete all letters strictly between $i$ and $T-i$ in the final word before counting them. These are exactly the letters inserted after this stage.

**Independence of stage records.** The triples $(P_i,Q_i,Z_i)$ are mutually independent over stages before screening. Indeed the same transition probabilities determine the entire triple given the preceding history. Each triple starts at zero, and the high and low insertion counts are deterministic. Save the third coordinate at stage completion. Later insertions leave this saved value unchanged, as deleting those insertions recovers the earlier word. The first two coordinates persist in the actual word as shown above. Thus the conditional expectation of any test of the last triple is its ordinary expectation. Removing one test at a time from a product proves the claim. At the central stage all three coordinates coincide. See the [insertion proof](../../lean/Counting/Complements/MatchFrozen.lean) and [joint law](../../lean/Counting/Complements/MatchRecord.lean).

Equivalently start with a terminal function $f_i(p,q)$ and, in reverse insertion order for this stage, replace its value at each state by the weighted mean at its successors. Evaluate at the zero state. For the center use $f_i(s,s)$. This is the [backward evaluation](../../lean/Counting/Complements/StageFactor.lean) used in Lean. Only one stage changes its test at each step. Multiplication of the resulting factors gives the joint expectation without enumerating full words.

### A coefficient formula for one stage

Write $B=b_h$ for the **total** number of copies of $h$ in this stage. Before the stage there are $R=1+\sum_{a>h}b_a-\sum_{a<i}b_a$ available slots. Put $D=R+B$. For $B>0$ feasibility forces $R>0$. Define

$$
 w_r=\frac{\binom Rr\binom{B-1}{r-1}}{\binom{D-1}B},
 \qquad 1\le r\le\min(R,B).
$$

For $B=0$ use only $r=0$ with weight one, even if $R=0$. For $i<h$ put $n=b_i$. The joint generating function is

$$
 \mathbb E[u^{P_i}v^{Q_i}]=
 \frac{1}{\binom Dn}\sum_r w_r [x^n]
 (1+x)^{R-r}(1+ux)^r(1+vx)^r(1+uvx)^{B-r}.
$$

At the center use $\sum_r w_r u^{B-r}$ for the common count taken once. Substituting $u=v=z$ in the noncentral factors and $u=z$ at the center gives the product in Section 7 after multiplication by $z^{b_T}$.

**Proof.** Each old available slot can receive a run of copies of $h$. A run of length $j$ offers $j+1$ slots for the next copy. After $k$ copies the vector of run lengths is uniform over weak compositions of $k$ into $R$ parts. Indeed, any vector of total $k+1$ receives probability from its predecessors proportional to the sum of its positive entries divided by $R+k$, a constant. The empty initial vector starts the induction. Choosing the $r$ occupied slots and then a positive composition gives $w_r$. Equivalently, if $N_{k,r}$ counts these vectors, the transition is

$$
 (k+1)N_{k+1,r+1}=(k+r+1)N_{k,r+1}+(R-r)N_{k,r}.
$$

This is the [count identity](../../lean/Counting/Complements/RunMass.lean) used in the [normalized recursion](../../lean/Counting/Complements/RunHigh.lean). There are $B-r$ internal bonds, proving the center formula.

Otherwise the $n$ low insertions consume distinct slots uniformly without replacement. Each run contributes two boundary slots, one for each orientation, and its internal slots give both hits at once. The $R-r$ untouched slots give neither. Selecting an unordered subset gives exactly the displayed coefficient, since all $n!$ orders have the same probability. For a direct check against the recursion, differentiate the product in $x$. Each differentiated factor selects one first slot and leaves the product for the remaining slots. Taking degree $n-1$ counts every selection $n$ times, canceled by $n\binom Dn=D\binom{D-1}{n-1}$ for $n>0$. The constant term handles $n=0$. See the [coefficient identity](../../lean/Counting/Complements/RunPoly.lean), [draw recursion](../../lean/Counting/Complements/RunLow.lean) and [full formula](../../lean/Counting/Complements/RunFormula.lean).

### Two products suffice for both orientations

Suppose $i<h$ and $B,n>0$. Define the unnormalized hypergeometric polynomial

$$
 H(a,b,k;z)=[t^k]\, (1+t)^a(1+zt)^b.
$$

Write $L=D-1$. For $0\le k\le L$ set

$$
 S_k(u,v)=H(R,B-1,k;u)H(L-k,k,B;v),
$$

and set $S_{L+1}=0$. Then

$$
 \binom Dn\binom LB\mathbb E[u^{P_i}v^{Q_i}]
 = S_n(u,v)+u S_{n-1}(u,v).
$$

In particular the joint probability matrix has rank at most two, since each product gives an outer product of coefficient vectors. This bound need not be one. With $R=B=n=1$ the generating function is $(u+v)/2$.

**Proof.** Form the bivariate polynomial

$$
 (1+ux)\big((1+x)+y(1+vx)\big)^R
 \big((1+ux)+y(1+uvx)\big)^{B-1}.
$$

Take $[y^B]$ first. Choosing $r$ factors of $y$ from the first power forces $B-r$ from the second. The multiplicity is $\binom Rr\binom{B-1}{r-1}$, and the prefactor raises the exponent of $1+ux$ from $r-1$ to $r$. Taking $[x^n]$ now gives the unnormalized run sum above.

In the other order, rewrite the two bases as $(1+y)+x(1+vy)$ and $(1+y)+ux(1+vy)$. Selecting $k$ copies of $x$ from the powers gives $H(R,B-1,k;u)(1+y)^{L-k}(1+vy)^k$. The prefactor leaves the choices $k=n,n-1$ with weights $1,u$. Taking $[y^B]$ proves the identity. For $n=D$ only the second choice survives and the normalized result is $(uv)^B$. If either letter is absent both orientation counts vanish.

The formal proof [exchanges coefficients](../../lean/Counting/Complements/RunSwap.lean), evaluates the [first](../../lean/Counting/Complements/RunLeft.lean) and [second](../../lean/Counting/Complements/RunRight.lean) expansions and [applies the identity to the uniform word average](../../lean/Counting/Complements/RunRank.lean). Lean uses natural subtraction in $L-k$ even at $k=L+1$, where the first polynomial already vanishes.

### Real stability and a Poisson binomial law

**Theorem.** For every feasible inventory of positive gaps under the adjacent-sum constraint, the number of representations of $T$ in a uniform admissible word has a Poisson binomial distribution. More precisely, if $W$ is the set of these words and $N_T(w)$ counts all nonempty consecutive segments summing to $T$, there is a finite multiset of parameters $0<p_j\le1$ such that

$$
 |W|^{-1}\sum_{w\in W}z^{N_T(w)}=\prod_j(1-p_j+p_j z).
$$

For a noncentral complementary pair, the joint generating polynomial in the two orientations is real stable, meaning it has no zeros when both arguments have positive imaginary part.

**A coefficient inequality.** Write $[x,y]=\operatorname{Im}(\bar x y)$ and fix $\operatorname{Im}z>0$. For $h_k=H(a,b,k;z)$ and $0\le k<a+b$ we claim

$$
 [h_k,h_{k+1}]\ge0,\qquad [h_{k+1},zh_k]\ge0.
$$

The first is strict if $b>0$, the second if $a>0$. Consequently all $h_k$ through degree $a+b$ are nonzero. The case $k=0$ follows from $h_0=1$ and $h_1=a+bz$. Induct on $k$ simultaneously for all $a,b$. Differentiation in the coefficient variable gives

$$
 (k+1)h_{k+1}=aH(a-1,b,k;z)+bzH(a,b-1,k;z),
$$

omitting terms with zero multiplier. For the first term let $x,y$ be coefficients $k-1,k$ after removing one ordinary factor. Then $h_k=y+x$. We have $[y+x,y]=[x,y]\ge0$ and $[y,z(y+x)]=|y|^2\operatorname{Im}z+[y,zx]>0$. For the second term take $x,y$ after removing one marked factor. Now $h_k=y+zx$, with

$$
 [y+zx,zy]=|y|^2\operatorname{Im}z+|z|^2[x,y]>0,\qquad
 [zy,z(y+zx)]=|z|^2[y,zx]\ge0.
$$

In both cases $y\ne0$ by induction. Bilinearity over the reals proves the claim.

**No cancellation.** Take $B,n>0$ and $R>0$, as required to insert a nonempty high batch. First let $n\le L$. Set $A_k=H(R,B-1,k;u)$ and $G_k=H(L-k,k,B;v)$. The coefficient inequality gives $[A_n,uA_{n-1}]>0$. We also have $[G_{n-1},G_n]>0$. Indeed, take $x,y$ to be coefficients $B-1,B$ for $H(L-n,n-1,\cdot;v)$. Then $G_{n-1}=y+x$ and $G_n=y+vx$. Their bracket is

$$
 [x,y]+[y,vx]+|x|^2\operatorname{Im}v>0.
$$

Here $x\ne0$ since $B\le L$. If $B=L$, $y=0$ and the last term alone suffices. For any $[s,t]>0$ and $[p,q]>0$, the sum $sq+tp$ is nonzero since its bracket against $sp$ in the first slot is $|s|^2[p,q]+|p|^2[s,t]>0$. This applies to the rank-two numerator with $(s,t,p,q)=(A_n,uA_{n-1},G_{n-1},G_n)$. If $n=L+1$, only $uA_LG_L$ survives and all factors are nonzero. If either batch is empty the joint polynomial is constant one.

**From pairs to words.** At the center, for $B>0$ the run formula has numerator $H(R,B-1,B;z)$, since the term with $r$ occupied slots contributes $\binom Rr\binom{B-1}{B-r}z^{B-r}$. This too is zero-free in the upper half-plane. Multiply the diagonal pair factors, the center factor if present, and the single-gap monomial. The preceding product identity holds for real arguments and hence for all complex arguments by polynomial identity. The coefficients are real, so conjugation excludes lower half-plane roots as well. Positive real arguments give positive values. Each root $r$ is therefore nonpositive and contributes $(z-r)/(1-r)$ after normalization at one. This gives $p=1/(1-r)$ and proves the theorem, including the empty product.

The independent Bernoulli variables describe the distribution of the total. The actual overlapping segments need not have independent indicators.

**Failure at the very next distance.** Take $T=5$ and gaps $2,3,3,4$. All twelve distinct words satisfy the adjacent-sum condition. The only segments with sum six are the adjacent pair of threes and the pair consisting of two and four in either order. Each adjacency occurs in six words by merging it into a block. Both occur in four words, since either block can come first and the unequal pair has two orientations. Thus four words have each count zero, one and two. The [unnormalized polynomial](../../lean/Counting/Complements/StableNext.lean) is $4(1+z+z^2)$, with a root $(-1+i\sqrt{3})/2$ in the upper half-plane. Even the marginal law at $T+1$ need not be Poisson binomial.

Lean verifies the [coefficient inequalities](../../lean/Counting/Complements/StableHyper.lean), [two-variable numerator](../../lean/Counting/Complements/StableRank.lean), [stage factors](../../lean/Counting/Complements/StableLaw.lean), [zeros for actual words](../../lean/Counting/Complements/StableWord.lean) and [Bernoulli factorization](../../lean/Counting/Complements/StableBernoulli.lean).

### Application to the greedy inventory

Take the inventory from the beginning of this chapter and $T=K+2$. The single gaps saturate every capacity below $T$. Thus the constraints below $T$ are equivalent to adjacent sums at least $T$. The product above gives the exact distribution of the next distance, including its $t$ single gaps. Sum the coefficients through degree $K+1$ to obtain the fraction passing this test. For example, at $K=32$ the [integer calculation](../../tools/check_stages.py) gives fractions approximately $0.964707$, $0.101036$ and $2.40447\cdot10^{-9}$ for $t=0,16,32$ respectively. These are finite examples. Additional distance tests above $T$ are still necessary for the full ruler count.

### Loss from the first unsaturated capacity

**Theorem.** Let $K\ge2$, $0\le t\le K$ and $T=K+2$. Use $d-1$ copies of each gap $1\le d\le K+1$ and $t$ copies of $T$. Write $W$ for the nonempty family of distinct permutations with adjacent sums at least $T$, and $\mu$ for the mean of $N_T$ under the uniform law on $W$. Put $E_K=2+8(1+\log K)$. Then

$$
 K+t-E_K\le\mu\le K+t.
$$

For $1\le t\le K$ put $b=K+1-t$. The fraction passing the capacity at $T$ satisfies

$$
 \Pr(N_T\le K+1)\le
 \exp\left(b\log(K/b)+b-K+(1-b/K)E_K\right).
$$

If $t\ge 6+16(1+\log K)$, another bound is $\exp(-t^2/(32K))$. In particular the passing fraction tends to zero if $t/\sqrt K$ tends to infinity. At $t=K$ the first bound is $\exp(-K+O(\log K))$. These are one-sided estimates.

**Mean.** In a noncentral stage, each direction is marked at exactly $B$ of the $D$ positions after inserting the high batch. Sampling $n$ positions without replacement gives mean $2nB/D$ for the total. Equivalently, after $k$ draws with total $s$, the next expected increment is $(2B-s)/(D-k)$, giving the same result by induction. In the center the number of hits is $B-r$ where $r$ counts occupied original slots. For $B>0$ the uniform composition law gives each of the $R$ slots probability $B/(R+B-1)$ of being occupied. This follows by removing one item from that slot. The expected hit count is $B(B-1)/(R+B-1)$. Equivalently the expected increment of $r$ after $k$ high insertions is $(R-r)/(R+k)$, which yields the same mean starting with zero occupied slots.

Write $j=i-1$. The low and high multiplicities are $j$ and $K-j$ respectively, with a single batch in the center. Initially $R_0=1+t$. Each preceding stage $l$ adds $K-l$ positions and uses $l$, so $R_j=1+t+j(K-j+1)$. Thus

$$
 \mu=t+\sum_{j=0}^{\lfloor K/2\rfloor}m_j,\qquad
 m_j=\begin{cases}
 2j(K-j)/(1+t+K+j(K-j)) & 2j<K,\\
 j(j-1)/(j^2+2j+t) & 2j=K.
 \end{cases}
$$

The term $m_0$ is zero and every term lies in $[0,2]$. For $2j<K$ put $A=1+t+K$. Then $2-m_j=2A/(A+j(K-j))\le8/(j+1)$, since $A(j-3)\le4j(K-j)$ by $A\le2K+1$ and $2j\le K-1$. Summing just the terms $1\le j\le\lfloor(K-1)/2\rfloor$ and bounding the harmonic sum by $1+\log K$ proves the estimates. See the [stage expectations](../../lean/Counting/Complements/StableMean.lean), [inventory calculation](../../lean/Counting/Complements/StableInventory.lean) and [bounds](../../lean/Counting/Complements/StableBounds.lean).

**Lower tail.** The Bernoulli parameters sum to $\mu$ by differentiation at one. Every word has at least $t$ hits, so the generating polynomial is divisible by $z^t$. In the Bernoulli product only parameters equal to one can supply a zero at zero. Remove $t$ of them. Equivalently, for $0<x\le1$ the product is at most $x^t$. If $t>0$ and all parameters were below one, the product would be bounded below by its strictly positive value at zero. Removing a unit parameter divides by $x$ and the argument repeats. For $s\ge0$ use $1+y\le e^y$ on the remaining factors. Markov's inequality gives

$$
 \Pr(N_T\le K+1)\le
 \exp\left(sb+(e^{-s}-1)(\mu-t)\right).
$$

Take $s=\log(K/b)$ and use the lower mean bound. For the second estimate retain all parameters. Since $e^{-s}\le 1/(1+s)\le1-s+s^2$, the exponent is at most $s(K+1-\mu)+s^2\mu$. The stated condition gives $\mu\ge K+1+t/2$, while $\mu\le2K$. Set $s=t/(8K)$. See the [generating function bound](../../lean/Counting/Complements/StableMGF.lean) and [shifted estimate](../../lean/Counting/Complements/StablePoisson.lean).

**Consequence for minimum rulers.** If $K\ge3$ and the greedy span is attained, each minimum ruler with $1+K(K+1)/2+t$ marks, modulo translation and reflection, contributes exactly two words by the reflection argument. Both belong to $W$ and pass the threshold test. Hence the minimum-ruler count is at most $|W|/2$ times the first exponential bound when $1\le t\le K$. This [counting inequality](../../lean/Counting/Complements/StableRejection.lean) imposes no independence assumption on later distances. It does not estimate the additional loss at those distances.

### Matching exponential bounds for the first test

Keep the same nonempty family $W$ and set $Y=N_T-t$, $\lambda=\mathbb E Y$, and $F_{K,t}=\Pr(Y\le b)$ with $b=K+1-t$. For $K\ge2$ and $1\le t\le K$, put $I=b\log(K/b)+b-K$. Then

$$
 I-12-9\log K\le \log F_{K,t}\le I+10+8\log K.
$$

In particular at $t=K$ the log probability is $-K+O(\log K)$. The estimate is uniform but allows polynomial factors in the probability. The lower bound concerns the first test alone. Words passing it may fail a later test.

**No additional hits.** The key estimate is $\Pr(Y=0)\ge e^{-K}$, valid also at $t=0$. Recall $R=1+t+j(K-j+1)$, $B=K-j$, $D=R+B$. The group $j=0$ contributes no hits. For $0<2j<K$, put both arguments of the rank-two identity equal to zero. Since $H(a,b,k;0)=\binom ak$, the probability of zero hits is

$$
 \frac{\binom Rj}{\binom Dj}
 \frac{\binom{D-1-j}B}{\binom{D-1}B}.
$$

At $2j=K$ it is $\binom RB/\binom{D-1}B$ by the center formula. For integers $0\le n\le M$ and $d\ge0$ with $nd+n\le M+1$, one has

$$
 \frac{\binom{M+d}n}{\binom Mn}
 =\prod_{k=0}^{n-1}\left(1+\frac{d}{M-k}\right)\le e .
$$

Indeed for $n>0$ every term is at most $1+1/n$, and for $n=0$ the product is one. Use $(M,n,d)=(R,j,B)$ and $(D-1-j,B,j)$ in the two noncentral ratios. Both conditions follow from $R\ge1+j(B+1)$. At the center take $(R,B,B-1)$ with $B=j$. Every group after the first therefore contributes at least $e^{-2}$. Independence and $2\lfloor K/2\rfloor\le K$ give the [zero-hit bound](../../lean/Counting/Complements/StableVoid.lean).

**A coefficient inequality.** For any finite sum of independent Bernoulli variables with parameters $p_i$ and mean $\lambda$, write $P_j$ for its mass at $j$ and $P_{-i,j}$ for the mass after removing trial $i$, with negative indices assigned zero. For every integer $1\le j\le\lambda$,

$$
 jP_j\ge\lambda P_{j-1}.
$$

Indeed differentiation of the product gives $jP_j=\sum_i p_iP_{-i,j-1}$. Conditioning on trial $i$ in $P_{j-1}$ gives

$$
 jP_j-\lambda P_{j-1}
 =\sum_i p_i^2(P_{-i,j-1}-P_{-i,j-2}).
$$

Induct on $j$ simultaneously for all finite parameter lists. The summands are nonnegative at $j=1$. For $j>1$ the shortened mean is at least $j-1$, so induction gives $P_{-i,j-1}\ge P_{-i,j-2}$. Iteration gives $P_j\ge P_0\lambda^j/j!$ for $0\le j\le\lambda$. See the [coefficient argument](../../lean/Counting/Complements/StableCoefficients.lean) and the [residual polynomial for the actual words](../../lean/Counting/Complements/StableResidual.lean).

**Matching the upper bound.** Apply the inequality to $Y$ with $j=\min(b,\lfloor\lambda\rfloor)$. If $j>0$, the bound $\log(j!)\le j\log j-j+1+\log j$ gives

$$
 \log F_{K,t}\ge -K+j\log(\lambda/j)+j-1-\log j.
$$

When $b\le\lambda$, replacing $\lambda$ by $K$ inside the logarithm costs at most $b\log(K/\lambda)\le K-\lambda\le E_K$. When $b>\lambda$, drop the nonnegative log term and use $j>\lambda-1\ge K-E_K-1$ together with $I\le0$. If $j=0$, then $K<E_K+1$ and the zero-hit estimate suffices. The preceding exponential upper bound gives the other direction. The [formal result](../../lean/Counting/Complements/StablePoint.lean) states the two inequalities after exponentiation.

**Variance.** For the parameters of $Y$, let $S=\sum_i p_i^2$. For $0\le p\le1$,

$$
 1-p\le(1-p/2)^2(1-p^2/4)\le e^{-p-p^2/4}.
$$

The first inequality follows by expansion and the second from $1+x\le e^x$. Consequently $e^{-K}\le P_0\le e^{-\lambda-S/4}$, so $S\le4E_K$. Since each Bernoulli variance is $p_i-p_i^2$ and the auxiliary trials are independent, the variance of $N_T$ equals $\lambda-S$ and lies between $K-5E_K$ and $K$. The [Lean statement](../../lean/Counting/Complements/StableVariance.lean) gives the bounds on these parameter sums.

### Uniform relative error for the first test

Take $K\ge2$, $0\le t\le K$ and the uniform law on adjacency-valid words as above. This family is always [nonempty](../../lean/Counting/Complements/SteinStock.lean). Indeed, write $B_i$ for the inventory at $i$ and $P_i=\sum_{j\le i}B_j$ for the prefix count starting at one. At layer $i$ the number $R_i$ of letters compatible with $i$ is at least $P_i$. To see this, shift $1\le j\le i$ by $d=\max(0,K+1-i)$. The distinct images $j+d$ are compatible and $B_{j+d}\ge B_j$ since a positive shift stays within the increasing part. In the adjacency product the $B_i$ successive factors start at $R_i+1-P_{i-1}-\mathbf 1_{2i\ge K+2}\ge B_i$ and decrease by one. The product is positive, as is the count after dividing by the multiplicity factorials.

Write $b=K+1-t$, $a=\min(K,b)$, $z=a/K$, and $G(x)=\mathbb E x^Y$. Set

$$
 m=\frac{zG'(z)}{G(z)},\qquad
 H=\sum_{k=0}^b z^{b-k} e^{-m}\frac{m^k}{k!},\qquad
 A_{K,t}=\frac{G(z)}{z^b}H.
$$

The diagonal group factors above give $G$ by multiplication, omitting the deterministic $x^t$. One can evaluate each finite group formula and its derivative at $z$ and add the logarithmic derivatives. This avoids computing the coefficients of the full product or finding its roots. Local binomial sums and the displayed finite Poisson sum remain.

**Theorem.** Put $r=e^{-2}$, $C=1+1/r$ and $E_K=10+8\log K$. If $8CE_K\le\sqrt K$, then $A_{K,t}>0$ and

$$
 \left|\frac{F_{K,t}}{A_{K,t}}-1\right|
 \le \frac{16 C^2 E_K}{r\sqrt K}.
$$

In particular the ratio tends to one uniformly, even for $b=1$. At $t=0$ we use $z=1$ and retain the cutoff $K+1$ in the sum. The result concerns only distance $K+2$ under the adjacency condition.

**Separation and tilting.** Each group has mass at zero at least $r$ by the zero-hit calculation. For $|x|<r$ all its positive-degree terms together have absolute value at most $|x|$, so $G(x)>0$ there. Thus each residual Bernoulli parameter satisfies $rp_i\le1-p_i$ by considering the root $-(1-p_i)/p_i$ when $p_i>0$. In particular $1-p_i\ge1/C$.

Weighting a word by $z^Y/G(z)$ gives the generating function $G(zx)/G(z)$, with Bernoulli parameters $q_i=zp_i/(1-p_i+zp_i)$ and mean $m=\sum_i q_i$. For $f(k)=z^{b-k}$ on $0\le k\le b$ and zero elsewhere, the tilted sum $W$ satisfies

$$
 z^b F_{K,t}=G(z)\mathbb E f(W).
$$

This identity uses the full distributional factorization. It makes no independence assumption on overlapping segments. Since $0\le q_i-zp_i\le Cz p_i^2$ and $q_i\le Cz p_i$, the previous estimates on $\lambda$ and $S$ give

$$
 m\ge z(K-E_K)\ge a/2,\qquad
 |m-a|\le 4Cz E_K,\qquad
 \sum_i q_i^2\le4 C^2 z^2 E_K.
$$

Indeed $8CE_K\le\sqrt K$ implies $2E_K\le K$ and $(m-a)^2\le z^2 K/4\le m$.

**Poisson comparison.** Here is the Stein–Chen argument with the constant used in Lean. Write $\pi_k=e^{-m}m^k/k!$, $h(k)=f(k)-H$, $u(0)=0$ and

$$
 u(n)=\frac{\sum_{k<n}h(k)\pi_k}{n\pi_n}\quad(n\ge1).
$$

Then $m u(n+1)-n u(n)=h(n)$ by subtraction. Also $|(m-n)u(n)|\le1$. For $n\le m$ bound the absolute numerator after multiplication by $m-n$ by $\sum_{k<n}(m-k)\pi_k=n\pi_n$, using $|h|\le1$. For $n>m$ use the complementary sum since $h$ is centered, and bound by $\sum_{k\ge n}(k-m)\pi_k=n\pi_n$. Both sums telescope by $k\pi_k=m\pi_{k-1}$ for $k\ge1$. The equation now gives $|u(n+1)-u(n)|\le2/m$.

Realize $W$ as the sum of independent auxiliary trials and let $W_i$ omit trial $i$. Conditioning on that trial yields

$$
 \mathbb E h(W)=\sum_i q_i^2\,\mathbb E[u(W_i+2)-u(W_i+1)].
$$

Consequently $|\mathbb E f(W)-H|\le 2\sum_i q_i^2/m\le16 C^2 E_K/K$.

**A denominator bound.** The term $k=a$ has weight one since either $a=b$ or $z=1$. For $a\ge1$,

$$
 \log(a!)\le a\log a-a+1+\tfrac12\log a.
$$

Equality holds at one and the induction step follows from $(n+1/2)\log(1+1/n)\ge1$, obtained by differentiating $\log(1+x)-2x/(2+x)$ for $x\ge0$. Now $a\log(a/m)\le a(a/m-1)=a-m+(m-a)^2/m\le a-m+1$. Hence $H\ge\pi_a\ge r/\sqrt a\ge r/\sqrt K$. Dividing the absolute error by this lower bound proves the claim. Finally $E_K/\sqrt K\to0$, so the size condition holds eventually.

[Finite bound](../../lean/Counting/Complements/SteinRelative.lean) · [Limit](../../lean/Counting/Complements/SteinLimit.lean) · [Tilt identity](../../lean/Counting/Complements/SteinTilt.lean) · [Poisson comparison](../../lean/Counting/Complements/SteinTest.lean)

## 8. Finite dependence for a band of distances

Keep the uniform adjacency model of Section 7. Let $m_0=\lfloor T/2\rfloor$. We study all $M_{T+k}$ with $0\le 2k<T$ on the same random word. Here is a decomposition by rows $0\le j\le m_0$.

* For each adjacent pair $(a,b)$ with $a+b=T+k$, add one to row $j=\min(m_0,a,b)$ in column $k$.
* For each consecutive triple of sum $T+k$, add one to row $k$ in column $k$.

Write $Y_{j,k}$ for the entries, initially zero. Every segment of four or more letters has sum at least $2T$ by considering its first two disjoint pairs. Thus [the column totals](../../lean/Counting/Complements/BandRows.lean) give

$$
 M_{T+k}=b_{T+k}+\sum_{j=0}^{m_0}Y_{j,k}.
$$

**Separation theorem.** For every $1\le c\le m_0$, the two random arrays

$$
 (Y_{j,k}: j<c),\qquad (Y_{j,k}: j\ge c+k)
$$

are independent, jointly over all columns $0\le 2k<T$. In particular, for $0\le 2h<T$ the sequence of row vectors $(Y_{j,0},\ldots,Y_{j,h})$ is $h$-dependent. Any initial segment and any final segment separated by more than $h$ in row index are independent. There is no stationarity assumption. The [Lean statement](../../lean/Counting/Complements/BandLaw.lean) fills omitted entries with zeros and factors the expectation of every product of two real test functions. The column totals themselves may be dependent.

### What survives a cut

The insertion stage of $a$ is $\sigma(a)=\min(a,\max(T-a,0))$. Letters at least $T$ have stage zero. Call a letter early if its stage is less than $c$. The subword of early letters in the final word is exactly the word just before stage $c$. It is admissible by the construction in Section 7.

Every neighbour $b$ of a low letter $a$ satisfies $\sigma(b)\le a=\sigma(a)$, since $a+b\ge T$. Consequently an early low letter keeps its neighbours, including any missing neighbour at an end, through every later insertion. For a pair in row $j<c$ the smaller letter equals $j<m_0$ and is low. Such pairs can be read exactly from the early subword, with no false pairs created by deletion. This is the [frozen edge identity](../../lean/Counting/Complements/BandFrozen.lean).

For a triple $(a,b,e)$ of sum $T+k$, both outer letters are at most $k$, by the two adjacency inequalities. They are low since $2k<T$. If its row $k$ is less than $c$, both outer letters and the middle letter are early. Conversely, a qualifying triple in the early subword has low outer letters, so both bonds survive. This proves the [triple identity](../../lean/Counting/Complements/BandEarly.lean). The entire first array is now a function of the early subword.

### Why the remaining array forgets the early word

For an edge in row $j\ge c+k$ both letters are at least $c+k$. Since they sum to $T+k$, both are at most $T-c$. Hence both stages are at least $c$. No triple contributes to this side because its row equals $k$. It suffices to show that the joint counts of all ordered late-to-late edges are independent of the early word.

Hide the values of early letters by replacing them with zero when recording the endpoints of available slots. Use the same zero for a missing endpoint. Keep two tables of counts, one for available slots classified by their ordered visible endpoints, and one for actual adjacent pairs of late letters. Initially the second table is empty and the first has only type $(0,0)$. Its multiplicity is the known number of available slots, determined by the inventory alone.

At each later insertion of $x$, select an available type $(a,b)$ in proportion to its multiplicity. Remove one slot of this type. If $x$ is high, add slots $(a,x)$ and $(x,b)$. If $x$ is low, neither slot is available. In the second table remove one edge $(a,b)$ if both entries are nonzero. Add $(a,x)$ if $a$ is nonzero and $(x,b)$ if $b$ is nonzero. Missing endpoints and hidden letters give exactly the same updates. No other slot or edge changes.

The initial tables and their transition law are therefore independent of the particular early word. This proves [independence from the entire early subword](../../lean/Counting/Complements/BandTransport.lean) and hence the theorem. Lean represents each table by sums against arbitrary real weights. [The update](../../lean/Counting/Complements/BandState.lean) gives the new sums, [the kernel](../../lean/Counting/Complements/BandKernel.lean) averages over all possible insertions, and [backward induction](../../lean/Counting/Complements/BandSplit.lean) factors the expectation. This argument retains dependence among overlapping pairs and triples.

### Sharpness for general inventories

Fix any integer $h\ge1$ and $T\ge2h+6$. Use one copy each of

$$
 2,\quad h+2,\quad T-2,\quad 2T.
$$

The first two are low and compatible with both highs. The two high letters can be ordered in two ways, and the two lows placed in distinct slots among the three available in six ways. In these twelve equiprobable words, $Y_{2,0}$ records contact of $2$ with $T-2$, and $Y_{h+2,h}$ records contact of $h+2$ with $T-2$. Neither cell can receive a triple. Exactly two slots touch $T-2$. Each low is therefore in contact with probability $2/3$, and both are in contact with probability $1/3$. Their [covariance](../../lean/Counting/Complements/BandSharp.lean) equals $-1/9$. Thus $h$ cannot be replaced uniformly by $h-1$ in the row dependence statement.

This result applies before conditioning on the remaining distance capacities. For the greedy inventory take $T=K+2$. A formula for the joint probability of satisfying all those capacities is still needed for a relative equivalent without the large transfer table.

### Local statistics after the first test

Let $Y=M_T-b_T=\sum_j Y_{j,0}$. For $z>0$ write $\mathbb E_z$ for expectation after weighting words by $z^Y/G(z)$, where $G(z)=\mathbb E z^Y$. There are two ways to retain information about other distances when imposing a cutoff on $Y$.

**Stochastic domination after screening.** Take any positive inventory as in Section 7 and any subset $I$ of the stages $1,\ldots,\lfloor T/2\rfloor$, possibly nonconsecutive. Put $X=\sum_{i\in I}Y_{i,0}$ and $R=b_T+Y-X$. Whenever the event $M_T\le b$ has positive probability, every nondecreasing real function $f$ on the nonnegative integers satisfies

$$
 \mathbb E[f(X)\mid M_T\le b]\le\mathbb E f(X).
$$

Indeed $X$ and $R$ are independent before screening. To see this directly from Section 7, assign the variable $x$ to stages in $I$ and $y$ to the others. The joint generating polynomial factors into the marginal polynomials, including the fixed factor $y^{b_T}$. Comparing coefficients proves independence for arbitrary functions of the two sums. This also counts a central equal pair only once.

Let $a=\mathbb E f(X)$ and let $D$ be the event that $R\le b$ and $f(b-R)\ge a$, testing the second condition only when the first holds. Pointwise,

$$
 (f(X)-a)\mathbf1_{R+X\le b}\le(f(X)-a)\mathbf1_D.
$$

On passing outcomes outside $D$, monotonicity gives $f(X)\le f(b-R)<a$. On failing outcomes in $D$, it gives $f(X)\ge f(b-R)\ge a$. The two sides agree otherwise. The right side has expectation zero by independence, proving the claim after division by the passing probability.

Taking $f(x)=\mathbf1_{x\ge d}$ controls every upper tail. In the greedy stock with $K\ge2$ and $0\le t\le K$, take $b=K+1$, $I=\{i\}$ and $f(x)=x$. The event is nonempty by the zero-hit bound of Section 7. Each conditional stage mean is at most $2$ by the formulas for $m_{i-1}$ there, even when passing is exponentially rare. This controls single-stage hit counts without asserting independence after screening. It does not by itself control the two-sided slot overlaps in the next test.

See the [subtotal factorization](../../lean/Counting/Complements/MatchSubtotal.lean), [domination proof](../../lean/Counting/Complements/MatchDominance.lean) and [screened means](../../lean/Counting/Complements/MatchScreenMean.lean).

**Independent blocks under tilting.** The separation theorem holds under $\mathbb E_z$. Indeed column zero splits exactly across every cut. Writing $Y=Y_L+Y_R$, both the numerator for a product of tests and the normalizer factor across the cut, since the weights are $z^{Y_L}$ and $z^{Y_R}$. This argument would fail for a general weight on the total.

For a row interval $I=[l,i]$, keep the cells with $j\le i$, $2k<T$ and $j\ge l+k$, allowing all $j\le i$ when $l=0$. Set other entries to zero and call the resulting array $A_I$. For any family of disjoint intervals the arrays $A_I$ are mutually independent under the tilted law. Separate the last interval from the rest by cutting at its left endpoint, then induct. In particular each block knows $Y_I=\sum_{j\in I}Y_{j,0}$. At a positive left endpoint the omitted cells form a strip of width $k$ in column $k$.

**Exact screening by coefficient sums.** Take a partition of all rows into consecutive intervals. For arbitrary real functions $f_I$ define

$$
 P_I(x)=\mathbb E[f_I(A_I)x^{Y_I}].
$$

Write $[x^{\le b}]$ for the sum of coefficients of degrees zero through $b$. Then

$$
 \mathbb E\left[\mathbf 1_{Y\le b}\prod_I f_I(A_I)\right]
 = [x^{\le b}]\prod_I P_I(x).
$$

Indeed at $z=1$ the blocks are independent. Since $\sum_I Y_I=Y$, multiplying the local generating polynomials gives the polynomial for the product test marked by $Y$. Summing coefficients proves the formula. To get a conditional expectation divide by $\Pr(Y\le b)$ when positive. For one local test all other factors are ordinary first-column generating polynomials. For instance a cell $(j,1)$ with $j\ge1$ can be tested using just the block $[j-1,j]$ and singleton intervals outside it. This identity does not assert that the screened blocks are independent or give an efficient algorithm for all local laws.

**A uniform comparison for the greedy inventory.** Return to the notation $a,b,z,r,C,E_K$ of Section 7, with $T=K+2$ and $0\le t\le K$. Require $8CE_K\le\sqrt K$ and $16C^2 E_K/(r\sqrt K)\le1/2$. Both hold for all sufficiently large $K$. Given a tilted word, accept it with probability $u(Y)=z^{b-Y}$ if $Y\le b$ and zero otherwise. For every word test $f$,

$$
 \mathbb E_z[u(Y) f]=\alpha\,\mathbb E[f\mid Y\le b],\qquad
 \alpha=\frac{F_{K,t}z^b}{G(z)}\ge\frac{r}{2\sqrt a}.
$$

For the lower bound use $F_{K,t}\ge A_{K,t}/2$ and $H\ge r/\sqrt a$ from Section 7, which also prove positivity. For the identity, the two powers of $z$ multiply to the same $z^b$ for every passing word. Thus for any nonnegative $f$ the conditional expectation is at most $D\,\mathbb E_z f$ where $D=2\sqrt a/r$. In particular for nonnegative tests on disjoint blocks we obtain

$$
 \mathbb E\left[\prod_I f_I(A_I)\mid Y\le b\right]
 \le D\prod_I\mathbb E_z f_I(A_I).
$$

There is just one factor $D$ for the entire family. This comparison is useful for rare events under the tilt. It can be vacuous for probabilities of constant order.

**Overlapping windows.** Choose an integer $d\ge1$ and any set $S$ of row indices. For each $i\in S$ let $X_i$ be any real function of $A_{[\max(0,i+1-d),i]}$ with $\mathbb E_z e^{X_i}\le1$. In particular a test can use row $i$ in all columns $k<d$ with $2k<T$. Then

$$
 \mathbb E\left[\exp\left(\frac1d\sum_{i\in S} X_i\right)\,\middle|\,Y\le b\right]\le D.
$$

Group indices by residue modulo $d$. Windows within a class are disjoint, so the preceding product bound applies to the exponentials in each class. Pointwise the exponential of the average of the class sums is at most the average of their exponentials, by $e^x\ge 1+x$ applied after subtracting the average. Taking conditional expectations proves the bound. This controls a joint statistic without assuming independence between columns. It leaves the local exponential moments to be estimated.

[Weighted separation](../../lean/Counting/Complements/BandTilt.lean) · [Blocks](../../lean/Counting/Complements/BandBlocks.lean) · [Exact screening](../../lean/Counting/Complements/BandPolynomial.lean) · [Acceptance](../../lean/Counting/Complements/BandAccept.lean) · [Comparison](../../lean/Counting/Complements/BandTransfer.lean) · [Overlapping windows](../../lean/Counting/Complements/BandColors.lean)

### A short window for the entire joint transform

We now retain **all** cells, including those that cross a cut. We first give a relative estimate for products of one-dependent factors. The proof uses only a one-site separation identity, positivity and a uniform bound on the expected loss. It allows nonstationary laws and factors that can vanish.

**Window theorem.** Let $0\le f_i\le1$ for $i\ge0$. Assume that tests of factors strictly before $i$ are independent of products of factors starting at $i+1$. It suffices to have this factorization for products of past factors and their complements on distinct sites. A finite chain can be extended by ones. Put

$$
 Z(i,k)=\mathbb E\prod_{j=i}^{i+k-1} f_j,\qquad Z(i,0)=1.
$$

Suppose $\mathbb E(1-f_i)\le\varepsilon$ for all $i$, with $0<q\le1$ and $0\le\varepsilon\le q(1-q)$. For a nonnegative integer $m$ let $a_j=\max(0,j-2m)$ and set

$$
 W(n,m)=\prod_{j=0}^{n-1}\frac{Z(a_j,j-a_j+1)}{Z(a_j,j-a_j)},\qquad
 \rho=\frac{2\varepsilon}{q^4}.
$$

All denominators and numerators are positive, and

$$
 \left|\log\frac{Z(0,n)}{W(n,m)}\right|\le\frac{n}{q}\rho^m.
$$

For fixed $q,\varepsilon$ with $\rho<1$, choosing $m$ so that $n\rho^m\to0$ gives relative error tending to zero, also when the law varies with $n$. The longest window uses at most $2m+1$ factors.

**One-step lower bound.** Write $P_{i,k}$ for the product in $Z(i,k)$. If $A\ge0$ depends on sites strictly before $i$, then

$$
 \mathbb E[A f_i(1-f_{i+1})]\le\mathbb E[A(1-f_{i+1})]\le\varepsilon\mathbb E A.
$$

Thus $Z(i,k+1)\ge qZ(i,k)$ by induction. The first step uses $1-\varepsilon\ge q$. Thereafter the loss at the next step is at most $\varepsilon Z(i,k)$, which is at most $(1-q)Z(i,k+1)$.

**Cancellation across a missing site.** For nonnegative past tests $A,B$ at $i$ write $L_k(A)=\mathbb E[A P_{i,k}]$ and

$$
 D_{i,k}(A,B)=L_{k+1}(A)L_k(B)-L_k(A)L_{k+1}(B).
$$

The key estimate is

$$
 |D_{i,2m}(A,B)|\le (2\varepsilon)^m(\mathbb E A)\,\mathbb E B.
$$

At $m=0$ both products in the difference lie between zero and $\mathbb E A\,\mathbb E B$. For the induction write $U=A f_i$, $V=B f_i$, $g=f_{i+1}$ and $D=D_{i+2,k}$. Then $D(U,V)=0$ because the site $i+1$ is absent and each future product factors from both past tests. Bilinearity gives

$$
 D_{i,k+2}(A,B)=D(Ug,Vg)=-D(U(1-g),V)-D(Ug,V(1-g)).
$$

Each term carries one loss. The preceding one-step estimate bounds $\mathbb E[U(1-g)]$ by $\varepsilon\mathbb E A$ and $\mathbb E[V(1-g)]$ by $\varepsilon\mathbb E B$. The other test is bounded by its original value. Applying the induction hypothesis to the two terms proves the estimate. No separation of neighbouring sites has been used.

**Passing to ratios.** For $j=i+2m$ take $A=P_{0,i}$ and $B=1$. The two products in the determinant are

$$
 Z(0,j+1)Z(i,2m),\qquad Z(0,j)Z(i,2m+1).
$$

Both are at least $q^{4m+1}Z(0,i)$. For positive $x,y$, the difference of their logarithms has absolute value at most $|x-y|/\min(x,y)$ by $\log u\le u-1$. Consequently the error in one log ratio is at most $\rho^m/q$. For $j<2m$ the ratio is exact. Sum and telescope to prove the theorem.

**Application to the full band.** Under the tilted law $\mathbb E_z$ above take $d\ge1$, $2(d-1)<T$, and weights $\theta_k\ge0$. Partition rows by $i=\lfloor j/d\rfloor$ into $n=\lfloor\lfloor T/2\rfloor/d\rfloor+1$ groups and define

$$
 C_i=\sum_{\lfloor j/d\rfloor=i}\sum_{k=0}^{d-1}\theta_k Y_{j,k},
 \qquad f_i=e^{-C_i}.
$$

Groups before $i$ use only rows $j<id$. Groups starting at $i+1$ have $j\ge id+d\ge id+1+k$ for each $k<d$. Thus the cut $c=id+1$ separates them. If the cut is out of range the future factors are one. This verifies the required independence even though consecutive groups can interact. Summing by columns now gives

$$
 Z(0,n)=\mathbb E_z\exp\left(-\sum_{k=0}^{d-1}
 \theta_k(M_{T+k}-b_{T+k})\right).
$$

For example, if each $\mathbb E_z C_i\le1/10$, then $1-e^{-C_i}\le C_i$ permits $q=4/5$, $\varepsilon=1/10$. Here $\rho=125/256\le e^{-1/2}$ by $1+x\le e^x$. Taking $m=\lceil4\log(n+1)\rceil$ gives

$$
 \left|\log\frac{Z(0,n)}{W(n,m)}\right|
 \le \frac{5}{4(n+1)}.
$$

This is a relative approximation to a joint Laplace transform under a specified change of measure. The small-cost condition concerns the chosen weights and inventory. The theorem does not bound the cost of computing a window expectation or justify extracting rare joint coefficients from a real-axis approximation.

[Chain](../../lean/Counting/Complements/BandChain.lean) · [Cancellation](../../lean/Counting/Complements/BandContract.lean) · [Ratios](../../lean/Counting/Complements/BandRatios.lean) · [Window theorem](../../lean/Counting/Complements/BandWindow.lean) · [Grouping](../../lean/Counting/Complements/BandStripes.lean) · [Transform](../../lean/Counting/Complements/BandTransform.lean) · [Explicit bound](../../lean/Counting/Complements/BandShort.lean)

### Hard cutoffs for slot matchings

A real Laplace estimate alone need not control a cumulative probability at an integer threshold. We compare permutation scores directly with Poisson counts and apply the comparison to the second test after conditioning on the first.

**One matrix.** Let $A$ be a square matrix of nonnegative integers of order $N\ge1$. Let $r_x,c_y$ be nonnegative integer bounds with $A_{xy}\le r_x,c_y$. For a uniform permutation $\sigma$ set $X=\sum_x A_{x,\sigma(x)}$. Define

$$
 \mu=\frac{\sum_{x,y} A_{xy}}N,\qquad
 C=\frac{\sum_x r_x+\sum_y c_y}N,\qquad
 J=\frac1N\sum_{x,y}A_{xy}|A_{xy}-1|,\qquad
 L=J+\mu C.
$$

Each image is uniform, so $\mathbb E X=\mu$. If a real function $f$ on the nonnegative integers satisfies $|f(k+1)-f(k)|\le D$, then

$$
 |\mathbb E[\mu f(X+1)-X f(X)]|\le LD.
$$

To prove this, force $\sigma(x)=y$ by swapping the images of $x$ and $v=\sigma^{-1}(y)$. Denote the resulting score by $X^{xy}$. The forced permutation is uniform subject to this constraint. Indeed each target permutation has exactly $N$ preimages, one for each original image of $x$. Thus $\mathbb E[X f(X)]=N^{-1}\sum_{x,y} A_{xy}\mathbb E f(X^{xy})$. The change is exactly

$$
 X^{xy}-X=A_{xy}+A_{v,\sigma(x)}-A_{x,\sigma(x)}-A_{vy}.
$$

This includes $v=x$. The two terms in column $\sigma(x)$ have opposite signs, so their difference in absolute value is at most $c_{\sigma(x)}$. Also $A_{vy}\le r_v$. Uniformity of the two marginals gives $\mathbb E|X+1-X^{xy}|\le |A_{xy}-1|+C$. Telescope the differences of $f$ and sum with weights $A_{xy}/N$.

For two binary endpoint marks on each side, $A_{xy}=a_x u_y+b_x v_y$, take $r_x=a_x+b_x$, $c_y=u_y+v_y$. Then

$$
 N\mu=(\sum a_x)(\sum u_y)+(\sum b_x)(\sum v_y),\qquad
 NJ=2(\sum a_x b_x)(\sum u_y v_y).
$$

These follow by expansion. The second expression counts the cells with two simultaneous hits, with multiplicity two.

**A fixed Poisson reference.** For independent matrices with independent uniform matchings, let $X$ denote the sum of the scores, $\mu$ the sum of the means and $L$ the sum of the loss bounds. The same inequality holds by conditioning on the other matchings in each summand and translating $f$. For a deterministic shift $s\ge0$, an integer, and any $m\ge1$, we obtain for every $0\le h\le1$

$$
 |\mathbb E h(s+X)-\mathbb E h(P)|\le
 \frac{2L}{m}+\frac{7}{\sqrt m}(|m-\mu|+s),\qquad P\sim\mathrm{Poisson}(m).
$$

Use the Stein solution $u$ of Section 7 with centered test $h-\mathbb E h(P)$. Besides the difference bound $2/m$, we have $|u(k)|\le7/\sqrt m$. In fact $|(m-k)u(k)|\le1$ suffices when $|m-k|\ge\sqrt m$. Otherwise advance $\lceil2\sqrt m\rceil\le3\sqrt m$ steps, use the far bound there and telescope back. Apply the matching inequality to $f(k)=u(s+k)$. The remaining terms are $(m-\mu)f(X+1)-s f(X)$, giving the claim. Taking $h(k)=\mathbf1_{k\le b}$ gives the hard cutoff. One may average the inequality over any finite mixture of records with different matrices and shifts, keeping $m$ fixed. If the physical row order at each step is a permutation determined by the previous history, composing a fresh uniform matching with the inverse row order is a bijection on the permutation group. Backward induction therefore gives the same sum law.

**One cut at a time.** There is also a version without joint independence. On a finite uniform probability space suppose $W=S+\sum_i X_i$ with nonnegative integer summands. At each index $i$ let $B_i$ be a random matrix with bounds as above. Require the following identity for every real test $H$, separately at each index. Given the sampled outcome, form $X'_i$ using a fresh uniform permutation of $B_i$. Require

$$
 \mathbb E H(X_i,W)=\mathbb E H(X'_i,W-X_i+X'_i).
$$

Take real $u_i$ summing to $m\ge1$. Then for the same tests $h$,

$$
 |\mathbb E h(W)-\mathbb E h(P)|
 \le \sum_i\mathbb E\left[\frac{2L_i}m+\frac{7|u_i-\mu_i|}{\sqrt m}\right]
 +\frac{7\mathbb E S}{\sqrt m}.
$$

Indeed apply the identity to $H(x,w)=u_i u(w+1)-x u(w)$. Conditional on the original outcome, apply the single-matrix bound to $k\mapsto u(W-X_i+k)$, and bound the change from $\mu_i$ to $u_i$ using the supremum estimate. Sum and include the term $-S u(W)$.

**Scope for rulers.** In the greedy stock with $T=K+2$, $K\ge2$, there are no gaps of size one or $T+1$. Every segment of at least three letters has sum at least $T+2$. Thus $W=M_{T+1}$ is exactly the sum of the counts $X_i$ of adjacent pairs $\{i,T+1-i\}$ in either orientation for $2\le i\le\lfloor T/2\rfloor$, plus $S$. Here $S=0$ for even $T$ and counts equal pairs of $(T+1)/2$ for odd $T$. This follows by partitioning unequal pairs by their smaller entry. With $u_i=2$ the reference mean is $2\lfloor K/2\rfloor$. Take $0\le t\le K+1$ and sample uniformly among valid words with $M_T\le K+1$. This set is nonempty since the probability of no additional hits in Section 7 is at least $e^{-K}$ and then $M_T=t$. The [second test bound](../../lean/Counting/Complements/MatchResample.lean) is the preceding inequality with $h(k)=\mathbf1_{k\le K+2}$ and the following matrices.

**Permuting whole runs.** Fix one cut $i$. Place a sentinel $T+2$ at either end. Keep as anchors all letters outside $[i,T-i]$, including the sentinels. Call an anchor high if it exceeds $T-i$. A lower anchor is less than $i$ and cannot touch a letter in the interval, since their sum would be less than $T$. Thus between consecutive anchors there is an available slot precisely when both are high. Record its entire intervening list as a column, even if empty. There is at least one slot since $i$ occurs $i-1$ times.

Permute the lists among these slots. Internal edges travel with their lists. Each new edge at a slot has sum strictly greater than $T$, including the direct high-to-high edge for an empty list. The edges outside slots stay fixed. Hence legality and the number of pairs summing to $T$ are preserved. As $M_T$ is this number plus $t$, the first test is unchanged. Parsing again recovers exactly the same anchors and the permuted lists. Applying the inverse permutation therefore restores the original word even when several lists coincide.

Write $q=T+1-i$. For slot $x$ let $a_x,b_x$ indicate that its left and right anchors equal $q$. For list $y$ let $u_y,v_y$ indicate that its first and last entries equal $i$, both zero for the empty list. Use

$$
 A_{xy}=a_xu_y+b_xv_y,\qquad r_x=a_x+b_x,\qquad c_y=u_y+v_y.
$$

A high anchor is at least $q$, and two high anchors sum to at least $T+2$. Thus the only slot edges of sum $T+1$ join $q$ to $i$. Conversely every such pair crosses a slot boundary. Sentinels never contribute. The score after permutation is exactly $X'_i$, counting both ends even for a singleton list. Consequently $W$ changes to $W-X_i+X'_i$.

For each fixed slot count, every fixed permutation acts bijectively on the words with that count. Average the test over these words, then over permutations, and finally over slot counts with their original probabilities. This proves the required identity separately for each cut, with no independence assumption between cuts. The [finite checks](../../tools/check_matches.py) also compare small examples with the matching model. We next bound the overlap and central terms. We then bound the crowding and mean discrepancies to obtain the two-test count.

### Overlap after the first test

Write $\mathbb E_*$ for expectation after the first test. For $K\ge2$ and $0\le t\le K+1$ we have

$$
 \sum_{i=2}^{\lfloor T/2\rfloor}\mathbb E_*J_i
 \le 4e^2(1+\log K),\qquad \mathbb E_* S\le 2e^2.
$$

**Conditioning a stage record.** Fix stage $j$, write $Y_j$ for its contribution to $M_T$ and $R'=M_T-Y_j$. Let $F$ be any nonnegative function of its triple. Both $F$ and $\mathbf1_{Y_j=0}$ are independent of $R'$ before screening. Put $p=\Pr(Y_j=0)$. Whenever $p>0$ and the conditioning event has positive probability,

$$
 \mathbb E[F\mid M_T\le b]\le \mathbb E F/p.
$$

Indeed the numerator before normalization is at most $\mathbb E F\Pr(R'\le b)$ and the denominator is at least $p\Pr(R'\le b)$. Equivalently, if $\mathbb E F\le mp$ with $m\ge0$, bound $(F-m)\mathbf1_{M_T\le b}$ from above by $(F-m\mathbf1_{Y_j=0})\mathbf1_{R'\le b}$ and take expectations. This is the [finite screening lemma](../../lean/Counting/Complements/MatchGate.lean). In the greedy inventory the single-stage zero-hit estimate in Section 7 gives $p\ge e^{-2}$, including stage one where $p=1$.

**Saved pairs.** Suppose $2j<T$. At stage $j$ put $B=K+1-j$, $n=j-1$, $R=1+t+n(B+1)$ and $D=R+B$. Just after the high insertions the expected number of high-high pairs of the new value is $B(B-1)/(D-1)$ by the occupied-slot computation in Section 7. Each such pair corresponds to one of the $D$ slots. Inserting the lows selects $n$ slots uniformly without replacement, so each pair survives with probability $(D-n)/D$. Equivalently, with $z$ pairs and $d$ slots left, one draw decreases the expected count by $z/d$. As $D-1=t+jB+j-1\ge jB$ and $B\le K$,

$$
 \mathbb E Z_j=\frac{D-n}{D}\frac{B(B-1)}{D-1}\le K/j,\qquad
 \mathbb E_* Z_j\le e^2 K/j.
$$

For odd $T$, take $j=\lfloor T/2\rfloor$. No letters are deleted, so $S=Z_j$ and $K/j\le2$. Even $T$ gives $S=0$.

**Counting double hits.** At cut $i=j+1$ the anchors are precisely the stage-$j$ word with two sentinels. A row has both flags exactly when its anchors are both $T-j$. Every such pair defines a slot, so the number of these rows is $Z_j$. Of the columns at most $j$ have both flags since each consumes at least one copy of $i$. The number of slots is $N=1+t+j(K+1-j)$ by the inventory calculation in Section 7. Indeed every earlier low blocks two distinct slots among all gaps between successive anchors. Thus $2N\ge jK$. A cell contributes to $J_i$ only when both flags occur on each side, and then its numerator contribution is two. Hence

$$
 J_{j+1}\le 2Z_j j/N\le4 Z_j/K,\qquad
 \mathbb E_*J_{j+1}\le 4e^2/j.
$$

Sum over $1\le j\le\lfloor K/2\rfloor$ and use the harmonic sum bound. The factors $2/m$ and $7/\sqrt m$ in the comparison make these two contributions vanish. See the [saved-pair estimate](../../lean/Counting/Complements/MatchResidual.lean) and the [overlap sum](../../lean/Counting/Complements/MatchOverlap.lean).

[Swap](../../lean/Counting/Complements/MatchSwap.lean) · [Matrix bound](../../lean/Counting/Complements/MatchOperator.lean) · [Cutoff](../../lean/Counting/Complements/MatchCutoff.lean) · [Endpoint marks](../../lean/Counting/Complements/MatchFlags.lean) · [Mixtures](../../lean/Counting/Complements/MatchMixture.lean) · [Local comparison](../../lean/Counting/Complements/MatchLocal.lean) · [Second distance](../../lean/Counting/Complements/MatchSecond.lean)

### Relative enumeration after two tests

Let $V_{K,t}$ be the number of distinct adjacency-valid words in the greedy inventory. Let $D_{K,t}$ count those also satisfying $M_{K+2}\le K+1$ and $M_{K+3}\le K+2$. These words may still violate a later constraint. Uniformly for integers $0\le t\le K$,

$$
 D_{K,t}\sim \frac{1}{2} V_{K,t} A_{K,t}\qquad(K\to\infty).
$$

Here $A_{K,t}$ is the single-point approximation of Section 7. The [Lean count theorem](../../lean/Counting/Complements/MatchTwo.lean) uses the adjacency product divided by the multiplicity factorials for $V_{K,t}$. Equivalently, for each $0\le j\le\lfloor K/2\rfloor$ put $R=1+t+j(K+1-j)$ and $H=K-j$. Multiply $\binom{R+H-1}{H}$ over all stages and $\binom{R+H}{j}$ over noncentral stages. These factors distribute identical high letters into slots and select slots for the lows. Unique deletion in reverse stage order gives the same count.

More precisely, let $m=2\lfloor K/2\rfloor$, $L=1+\log K$ and $p_*=\Pr_*(M_{K+3}\le K+2)$. For $K\ge2$,

$$
 |p_*-\frac{1}{2}|\le (4e^2+8)L\,\frac2m+
 (14L+2e^2)\frac7{\sqrt m}+\frac{27}{\sqrt m}.
$$

**Row and column deficits.** Fix a cut $i=j+1$. Write $B=K+1-j$ for the multiplicity of $q=T-j$ and $N=jB+1+t$ for the number of slots. Let $a,b,u,v$ be the sums of the four flags $a_x,b_x,u_y,v_y$ respectively. Let $Y_l$ count the first-test pairs of stage $l$, counting an equal pair only once. Then

$$
 0\le a,b\le B,\quad 2B-a-b\le2Y_j,\qquad
 0\le u,v\le j,\quad 2j-u-v\le2Y_i.
$$

Indeed each $q$ is a left anchor of a slot unless its next anchor is low. In that case no intervening list is possible. The next letter is at most $j$ and must be at least $T-q=j$. The loss thus counts pairs $(q,j)$. The reverse orientation gives the other row loss. Each copy of $i$ belongs to a list. Unless it starts the list, its predecessor lies in $[i,T-i]$ and must be at least $T-i$, forcing equality. The end flag works in reverse. At $2i=T$ the same equal pair can cause both losses, explaining the factor two.

The mean is $\mu_i=(au+bv)/N$ and $C_i=(a+b+u+v)/N$. Since $j\le B$, $jB\le N\le jB+3B$, we get $\mu_i\le2$ and $C_i\le4/j$. Moreover

$$
 2N-au-bv\le 2(N-jB)+j(2B-a-b)+B(2j-u-v)
 \le B(6+2Y_j+2Y_i).
$$

The first inequality drops the nonnegative products $(B-a)(j-u)$ and $(B-b)(j-v)$. Divide by $N$ and use the earlier bound $\mathbb E_*Y_l\le2$. Harmonic summation gives the [two remaining estimates](../../lean/Counting/Complements/MatchPoint.lean)

$$
 \sum_i\mathbb E_*(\mu_i C_i)\le8L,\qquad
 \sum_i\mathbb E_*|2-\mu_i|\le14L.
$$

**Poisson reflection at the cutoff.** For a general $m\ge1$ and an integer $m\le b\le m+3$, write $p_k=\Pr(P=k)$ for $P$ Poisson of mean $m$, $h(k)=\mathbf1_{k\le b}$ and $\alpha=\mathbb E h(P)$. Take the Stein solution $f$ above with $f(0)=0$, $m f(y+1)-y f(y)=h(y)-\alpha$, $|f|\le7/\sqrt m$ and first differences bounded by $2/m$. Define $U_k=kp_k f(2b+2-k)$, extending $f$ by zero at negative indices. For $k\le2b+1$ set $y=2b+1-k$. Since $h(y)=1-h(k)$ and $(k+1)p_{k+1}=mp_k$,

$$
 (1-h(k)-\alpha)p_k+U_{k+1}-U_k
 =p_k\big[(m-k)(f(y+1)-f(y))+(2m-2b-1)f(y)\big].
$$

The absolute value is at most $p_k(2|m-k|/m+49/\sqrt m)$. For $k>2b+1$ both flux terms vanish, and the same bound holds since $k-m\ge m$. Summing cancels the differences as $U_0=0$ and $U_k$ eventually vanishes. Shifting the Poisson recurrence once and twice gives $\mathbb E P=m$ and $\mathbb E[P(P-1)]=m^2$. Thus $\mathbb E(P-m)^2=m$, and $|x|\le\sqrt m+x^2/\sqrt m$ gives $\mathbb E|P-m|\le2\sqrt m$. Consequently $|1-2\alpha|\le53/\sqrt m$, so $|\alpha-1/2|\le27/\sqrt m$. See the [pointwise identity and bound](../../lean/Counting/Complements/MatchReflect.lean) and [summation](../../lean/Counting/Complements/MatchHalf.lean).

Apply this with $b=K+2$, hence $b-m$ is two or three. Combining the four error terms in the matching comparison proves the [displayed bound](../../lean/Counting/Complements/MatchSecondBound.lean). Its right side is $O((1+\log K)/\sqrt K)$, independently of $t$. Finally $D_{K,t}=V_{K,t}F_{K,t}p_*$. The [conditional limit](../../lean/Counting/Complements/MatchRate.lean) and the relative estimate for $F_{K,t}$ prove the claim even for exponentially small first-test probabilities.

For an [explicit relative bound](../../lean/Counting/Complements/MatchExplicit.lean), denote the displayed upper bound for $|p_*-1/2|$ by $\delta_K$. Under the size condition in the first-test theorem, $V_{K,t}A_{K,t}/2>0$. Since $0\le p_*\le1$, expanding $2p_*(F_{K,t}/A_{K,t}-1)+2(p_*-1/2)$ gives

$$
 \left|\frac{D_{K,t}}{V_{K,t}A_{K,t}/2}-1\right|
 \le 2\frac{16 C^2 E_K}{r\sqrt K}+2\delta_K,
 \qquad r=e^{-2},\quad C=1+1/r,\quad E_K=10+8\log K.
$$

### Keeping the first-test history

Work under $\Pr_*$ with $K\ge2$ and $0\le t\le K$. Write $W=M_{T+1}$ and let $H$ retain, for every $1\le j\le\lfloor T/2\rfloor$, the counts of $(j,T-j)$ and $(T-j,j)$ and the number of adjacent $(T-j,T-j)$ after deleting letters strictly between $j$ and $T-j$. Put $\epsilon_K=\delta_K-27/\sqrt m$. For an independent $P$ of Poisson law with mean $m$,

$$
 d_{\mathrm{TV}}(\mathcal{L}_*(H,W),\mathcal{L}_*(H,P))\le\epsilon_K.
$$

This equals a bound on the average conditional distance, since the two laws have the same first marginal and the absolute differences can be summed separately at each history. Individual rare histories may have much larger errors.

**Proof.** First allow any observation $Z$ of the word. For cut $i$ and word $w$ write $Z_\sigma$ for its value after the block permutation $\sigma$, and $A$ for the second-test matrix with $N$ slots. Let $\sigma^{xy}$ force row $x$ to column $y$ by swapping its image with that of $\sigma^{-1}(y)$. Define

$$
 I(Z)=\sum_i\mathbb E_*\left[\frac1N\sum_{x,y} A_{xy}
 \Pr_\sigma(Z_\sigma\ne Z_{\sigma^{xy}})\right].
$$

For any joint test $0\le h(z,k)\le1$, solve the preceding Stein equation separately for each $z$, centering at $\mathbb E h(z,P)$. The uniform bounds still apply. At each cut the rearrangement bijection permits averaging the whole test over $\sigma$, including its observation. Write $s=W-X_i$ for the unchanged offset and $S_\sigma$ for the score. The forced permutation is uniform subject to the forced cell, since each output has $N$ preimages. Thus the score-weighted term becomes a sum with weights $A_{xy}/N$ of expectations of

$$
 f_{Z_{\sigma^{xy}}}(s+S_{\sigma^{xy}}).
$$

Replace its subscript by $Z_\sigma$. This costs at most $14/\sqrt m$ times the probability of a change per cell. The remaining comparison to $f_{Z_\sigma}(s+S_\sigma+1)$ uses the same pointwise difference bound $2/m$ as before, even though the subscript depends on $\sigma$. The mean discrepancies and central contribution use only the uniform supremum bound. Summing and omitting the reflection step gives [the joint bound](../../lean/Counting/Complements/MatchWatch.lean)

$$
 d_{\mathrm{TV}}(\mathcal{L}_*(Z,W),\mathcal{L}_*(Z,P))
 \le\epsilon_K+14 I(Z)/\sqrt m.
$$

For $Z=H$ all complementary counts are unchanged because movable seams have sum strictly above $T$. When $j<i$ the deletion removes every movable block. When $j\ge i$ it retains all anchors, and an open slot has both anchors strictly above $T-i\ge T-j$. No new equal pair of the required value can cross such a seam. Internal counts move with their blocks. Thus [every record is preserved](../../lean/Counting/Complements/MatchPreserve.lean), so $I(H)=0$. This proves the [uniform estimate and limit](../../lean/Counting/Complements/MatchHistory.lean).

**Additional edge counts.** Append a sentinel $K+4$ at each end. For any nonnegative integer edge cost, the sum on the padded path is a constant plus a matching score with [matrix](../../lean/Counting/Complements/MatchRim.lean) $C$. The constant counts fixed edges and block interiors. Cell $C_{xy}$ charges the two seams of block $y$ in slot $x$, or the direct anchor edge for an empty block. Let $r,c$ be its row and column maxima and $\mu_i$ the mean score of $A$. Put

$$
 B(C)=\frac1N\sum_{x,y} A_{xy}C_{xy}
       +\mu_i\left(\frac1N\sum_x r_x+\frac1N\sum_y c_y\right).
$$

If forcing changes the score, at least one affected entry is positive. Apart from the forced cell, all affected entries lie in row $\sigma^{-1}(y)$ or column $\sigma(x)$. Each index is uniform, so averaging the sum of these two maxima and $C_{xy}$ bounds the change probability. A union bound gives $I(Z)\le\sum_i\mathbb E_*\sum_C B(C)$ for $H$ together with any finite family of these costs. No independence between costs is required.

For $U=M_{T+2}$ take the indicator of an edge sum $T+2$. Sentinel edges cannot hit. No single letter reaches this sum, and a triple would require both ends to be $2$ by the adjacent inequalities, although only one $2$ is available. Four letters already cost at least $2T$. Hence this [edge count equals $U$](../../lean/Counting/Complements/MatchThird.lean). Write $B_*=\sum_i\mathbb E_* B(C)$ for this cost. Testing both cutoffs and applying Poisson reflection gives the [finite comparison](../../lean/Counting/Complements/MatchJoint.lean)

$$
 \left|\Pr_*(W\le K+2,U\le K+3)-\tfrac12\Pr_*(U\le K+3)\right|
 \le\delta_K+14 B_*/\sqrt m.
$$

We now prove $B_*=O(1+\log K)$, so the right side tends to zero uniformly.

**Which cells contribute to both tests?** Set $q=T+1-i$. Let $D$ count slots with anchor values $(q,q)$, $(q,q+1)$ or $(q+1,q)$, and $E$ count nonempty blocks having $i$ at either end. Count with multiplicity the slot ends of value at most $q+1$ and the nonempty block ends of value at most $i+1$, obtaining $R$ and $S$ respectively. A singleton has two ends. Add one to $S$ per empty block when $2i=T$. Then

$$
 B(C)\le DE/N+\mu_i(R+S)/N.
$$

Indeed a nonempty seam at the third distance has anchor at least $q$ and block end at least $i$, with sum $q+i+1$. This bounds both endpoints as required. An empty block can hit only when $2i=T$ and both anchors equal $q$, and never hits the second distance. A simultaneous hit needs opposite seams, one with values $q,i$ and the other with $q,i+1$ or $q+1,i$ in anchor-first order. Both scores then equal one. Thus the product is supported on the indicated [rectangle](../../lean/Counting/Complements/MatchRectangle.lean), and summing gives the inequality.

For the mixed anchor pairs the relevant word is the projection retaining letters at most $j=i-1$ or at least $T-j$. Its adjacent pairs can also be counted under rearrangement at cut $j$. All anchors of that cut survive the projection. Filter each block before charging its internal edges and its seams, treating a block that disappears as empty. Concatenation commutes with filtering, so the same fixed part plus matching score argument gives an [exact projected edge identity](../../lean/Counting/Complements/MatchProjected.lean).

### Decoupling the second and third distances

Under the same first-test conditioning, uniformly for $0\le t\le K$ and $K\ge2$,

$$
 B_*\le(4e^2+304)(1+\log K)+2.
$$

In particular, with $P$ independent of $(H,U)$,

$$
 d_{\mathrm{TV}}(\mathcal L_*(H,U,W),\mathcal L_*(H,U,P))
 \le\epsilon_K+14 B_*/\sqrt m=O((1+\log K)/\sqrt K).
$$

Thus even after retaining the **exact** value of the third count we may replace the second count by an independent Poisson variable in arbitrary bounded tests, with the stated error for tests in $[0,1]$. The law of $(H,U)$ is left unchanged.

**Proof.** Put $j=i-1$, $q=T-j$ and denote the width at cut $i$ by $N_i$. The [row](../../lean/Counting/Complements/MatchCapRows.lean) and [column](../../lean/Counting/Complements/MatchCapCols.lean) bounds are

$$
 R\le4(K+2),\qquad E\le i,\qquad S\le4i+z_iN_i,
 \qquad z_i=\mathbf1_{2i=T}.
$$

Indeed an eligible anchor is $q$ or $q+1$, never a sentinel, and each occurrence borders at most two slots. Each value occurs at most $K+2$ times. Each block counted by $E$ uses at least one $i$. The two possible low values $i,i+1$ have multiplicities $i-1,i$, and each occurrence supplies at most two ends. Empty blocks account for the extra term at the central cut.

For $j\ge2$, split $D$ into equal and mixed pairs. The expected equal count is at most $e^2 K/j$ by the high-high estimate above. Every mixed slot gives a distinct adjacent pair of values $q,q+1$ in either order in the projection after stage $j$. To estimate their count, rearrange at **cut $j$**. The filtered blocks contain only $j$ and $q$, and the anchors exclude $q$. Thus no mixed pair is fixed or internal. A mixed seam requires a slot end $q+1$ and a block end $q$. The number of eligible slot ends is bounded by the row estimate at cut $j$. For each such end a uniformly assigned block has the required end with probability at most the total number of occurrences of $q$ in all blocks divided by $N_j$. This remains true for singletons and repeated blocks because the permutation acts on indices. Averaging over the original word preserves the screened law. Hence the [mixed count](../../lean/Counting/Complements/MatchMixed.lean) has expectation at most

$$
 \frac{4(K+2)^2}{N_j}\le\frac{64K}{j},
 \qquad N_j\ge(j-1)K/2.
$$

For $j=1$ simply use $D\le R\le4(K+2)$. Consequently [in all cases](../../lean/Counting/Complements/MatchCloseBound.lean) we have $\mathbb E_*D\le(e^2+64)K/j$. Since $N_i\ge jK/2$, $i\le2j$, $2j\le K$ and $\mu_i\le2$, the rectangle inequality gives

$$
 B(C)\le 4D/K+48/j+2z_i,\qquad
 \mathbb E_*B(C)\le(4e^2+304)/j+2z_i.
$$

Here $R+S\le12K+z_iN_i$. The central term occurs at most once, so [summing](../../lean/Counting/Complements/MatchCrossLog.lean) proves the claim. In particular

$$
 \Pr_*(W\le K+2,U\le K+3)=\tfrac12\Pr_*(U\le K+3)
 +O((1+\log K)/\sqrt K).
$$

For both the total variation and the absolute cutoff error, [Lean](../../lean/Counting/Complements/MatchThirdRate.lean) also gives the looser common bound $(8850+156e^2)E_K/\sqrt K$ by using $\sqrt K\le2\sqrt m$, $B_*\le(4e^2+306)E_K$ and $\delta_K\le(282+44e^2)E_K/\sqrt K$. This is an additive estimate. We address the third marginal next.

### A comparison with a changing remainder

We next give a finite reduction for the marginal law of $U$. The issue is that a permutation used to sample one contribution can also change other contributions to the same count.

Let $Y=s+\sum_i X_i$ on a finite uniform space, with nonnegative integer terms, and retain an observation $Z$. Assign weights $u_i$ with sum $m\ge1$. For each $i$ suppose the joint law of $(Z,X_i,Y)$ can be sampled by drawing the original object, then a uniform matching $\sigma$, returning

$$
 (Z_\sigma,S_A(\sigma),d_\sigma+S_A(\sigma)).
$$

Here $A$ and an auxiliary matrix $C$ can depend on the object and on $i$. With these fixed, require $(Z_\sigma,d_\sigma)$ to be determined by the score $S_C(\sigma)$. Write $\mu$ for the matching mean of $A$ and $L$ for its loss, the overlap plus $\mu$ times the crowding. In $B(C)$ use $A$ as the primary matrix. Then the joint distance from replacing $Y$ by an independent Poisson variable of mean $m$ is at most

$$
 \mathcal E=\frac{7\mathbb E s}{\sqrt m}+
 \sum_i\mathbb E\left[
 \frac{2L}{m}+\frac{7|u_i-\mu|}{\sqrt m}+\frac{14 B(C)}{\sqrt m}
 \right].
$$

**Proof.** In the Stein equation with test indexed by $Z$, split the operator into $u_i f_Z(Y+1)-X_i f_Z(Y)$ and the remaining term $-s f_Z(Y)$. In the $i$th expectation use the stated sampling identity. Treat $(Z_\sigma,d_\sigma)$ as the observation and use $k\mapsto f_z(d+k)$ at observation $(z,d)$. Both uniform bounds survive translation. Forcing a cell can change the observation only if it changes the auxiliary score, so the earlier influence estimate applies. The mean discrepancy costs $7|u_i-\mu|/\sqrt m$. Sum the bounds and use the supremum bound for the remainder. This proves the [comparison](../../lean/Counting/Complements/MatchMoving.lean) even when the separate resamplings have no common coupling.

**Application.** Take $Y=U$, $Z=H$, $u_i=2$ at the usual cuts. Let $X_i$ count adjacent pairs with values $i,T+2-i$ in either order. Every edge of sum $T+2$ has smaller end at least two. The leftover $s$ counts just the equal central pair for even $T$, or the two orientations with smaller end $(T+1)/2$ for odd $T$. These cases follow by sorting the endpoints of each edge.

At cut $i$ use the same endpoint flags as for the second distance, replacing the marked anchor by $T+2-i$. This gives $A$. A pair contributing to $X_i$ must lie on a seam because $i$ is in a block and its partner is an anchor. Charge all other edges of sum $T+2$ separately, using their seam matrix as $C$. Include direct edges across empty slots. The resulting $d_\sigma$ is the fixed and internal charge plus $S_C(\sigma)$, while $H$ is invariant. The whole-block bijection now proves the [sampling identity](../../lean/Counting/Complements/MatchLead.lean).

Denote this instance of $\mathcal E$ by $\mathcal E_3$. For independent Poisson variables $P,Q$ of mean $m$, independent of $H$, the [marginal](../../lean/Counting/Complements/MatchMarginal.lean) and [product](../../lean/Counting/Complements/MatchProduct.lean) bounds give

$$
 d_{\mathrm{TV}}(\mathcal L_*(H,U,W),\mathcal L_*(H,Q,P))
 \le (8850+156e^2)E_K/\sqrt K+\mathcal E_3.
$$

First replace $W$ while retaining $(H,U)$, then average the joint test over $P$ and apply the marginal comparison to the resulting test of $(H,U)$. This bound still requires control of $\mathcal E_3$. The preceding logarithmic estimate uses different primary and auxiliary matrices.

### Relative enumeration after three tests

Let $D^{(3)}_{K,t}$ count adjacency-valid words passing the capacities at $T,T+1,T+2$, where $T=K+2$. Then, uniformly for $0\le t\le K$,

$$
 D^{(3)}_{K,t}\sim V_{K,t}A_{K,t}/4.
$$

In fact, under the first-test conditioning the joint law of $(H,U,W)$ is within $(22898+356e^2)E_K/\sqrt K$ in total variation of $(H,Q,P)$ for $K\ge6$. Thus the full first-test history can be retained while replacing both subsequent counts by independent Poisson variables. Later capacities are not included.

**Mean and crowding.** Use the changing-remainder comparison above. Put $j=i-1$, $B=K+1-j$, $q=T-j$ and $N=1+t+jB$. Write $a,b$ for the two row totals marking $q+1$, and $u,v$ for the column totals marking $i$. We have $j\le B$, $jB\le N\le jB+3B$, $a,b\le B+1$ and $u,v\le j$. At $j=1$ the marked anchor is $T$ with inventory $t\le K$. For $j\ge2$ its multiplicity is $B+1$. A missing row mark then puts the anchor next to a low letter at most $j$ and at least $j-1$ by the adjacency constraint. These two possibilities have sums $T$ and $T+1$. Thus, writing $Y_l$ for first-test hits at stage $l$ and $X$ for $Y_{j-1}$ plus the number of second-distance edges with smaller end $j$, we have

$$
 2B\le a+b+2X,\qquad 2j\le u+v+2Y_i.
$$

The column bound is unchanged. Under the screened law $\mathbb E_* X\le4$, since the second-distance summand has mean at most two by resampling at cut $j$ with the original second-distance matrix. Now $\mu=(au+bv)/N\le4$ and the crowding is at most $6/j$. Expanding the two nonnegative products $(B+1-a)(j-u)$ and $(B+1-b)(j-v)$ yields

$$
 2N-au-bv\le6B+2jX+2(B+1)Y_i.
$$

In the other direction $au+bv-2N\le2j$. Hence $|2-\mu|\le(8+2X+4Y_i)/j$ for $j\ge2$. At $j=1$ use $|2-\mu|\le2$. The [expected discrepancy](../../lean/Counting/Complements/MatchLeadSum.lean) and the mean times crowding are each at most $24/j$.

**Overlap and remainder.** Each double column uses an $i$, so the overlap is at most $2j/N\le4/K$ times the number of double rows. For $j\ge2$ such rows are equal adjacent $q+1$ pairs in the projection after stage $j$. Deleting the letters of stage $j$ retains these pairs, giving the earlier high-high bound $e^2K/(j-1)$ on their expected number. For $j=1$ at most $2(K+2)$ slot ends are marked. Consequently the [expected overlap](../../lean/Counting/Complements/MatchLeadOverlap.lean) is at most $(8e^2+16)/j$.

The [leftover](../../lean/Counting/Complements/MatchLeftover.lean) has mean at most $4(e^2+64)$. For even $K$ project through stage $K/2$ to retain every equal central pair, giving a bound $2e^2$. For odd $K$ project through stage $(K+1)/2$ to retain the central mixed pairs. The mixed estimate gives at most $128$.

**Changing seams.** For the new auxiliary matrix the previous endpoint bounds $R,S$ still apply, since removing primary hits only decreases costs. A simultaneous primary and auxiliary hit uses opposite seams with values $(q+1,i)$ and $(q,i+1)$ in anchor-first order. Thus the same rectangle with counts $D,E$ contains the support of the product. Using $\mu\le4$ now gives $B(C)\le4D/K+96/j+4z_i$. The [sum of expectations](../../lean/Counting/Complements/MatchLeadSum.lean) is at most $(4e^2+352)(1+\log K)+4$.

Putting $L_0=1+\log K$, the four estimates and $m\ge1$ give

$$
 \mathcal E_3\le\frac{L_0}{\sqrt m}
 [2(8e^2+40)+7\cdot24+14(4e^2+356)+28(e^2+64)]
 \le (14048+200e^2)E_K/\sqrt K.
$$

This [proves the marginal rate](../../lean/Counting/Complements/MatchMarginalRate.lean) and the stated product bound.

**Cutoffs and count.** Poisson reflection at $K+1$ and $K+2$ bounds each cumulative probability's distance from one half by $27/\sqrt m$. Their difference bounds the mass at $K+2$ by $54/\sqrt m$. The next atom is no larger by the Poisson recurrence. Thus the [third passage probability](../../lean/Counting/Complements/MatchThirdHalf.lean) differs from one half by at most $\mathcal E_3+81/\sqrt m$, including odd $K$. Set

$$
 b_K=(8850+156e^2)E_K/\sqrt K+
 \tfrac12((14048+200e^2)E_K/\sqrt K+81/\sqrt m).
$$

By the decoupling estimate the conditional probability $p$ of both subsequent tests passing satisfies $|p-1/4|\le b_K$. Counting each screened word with its two indicators gives $D^{(3)}_{K,t}=V_{K,t}F_{K,t}p$. Return to the first-test constants $r=e^{-2}$ and $C=1+1/r$. When $K\ge6$ and $8CE_K\le\sqrt K$ the first-test estimate has positive denominator. Expanding $4p(F_{K,t}/A_{K,t}-1)+4(p-1/4)$ and using $p\le1$ proves

$$
 \left|\frac{D^{(3)}_{K,t}}{V_{K,t}A_{K,t}/4}-1\right|
 \le 4\frac{16C^2E_K}{r\sqrt K}+4b_K.
$$

See the [exact count and limit](../../lean/Counting/Complements/MatchThree.lean), [finite bound](../../lean/Counting/Complements/MatchThreeError.lean) and `three_log_count(K, t)` in [the numerical script](../../tools/check_stages.py). The constants are intended for asymptotic control.

## 9. Rank bounds for transition tables

The rank-two formula in Section 7 need not persist across distances. For instance take $T=10$ and the multiset $2,3,7,8,12$. Both distances 10 and 11 arise only from adjacent pairs. Index the rows by the counts of increasing pairs of sums 10 and 11, and the columns by the analogous decreasing counts. In the order $(0,0),(0,1),(1,0),(2,0)$ on both axes, [direct enumeration](../../tools/check_orientation.py) gives the count matrix

$$
 \begin{pmatrix}0&2&4&2\\2&0&4&2\\4&4&8&0\\2&2&0&0\end{pmatrix}.
$$

Its entries sum to 36 and its determinant is 128, with [both the histogram and determinant checked in Lean](../../lean/Counting/Complements/MaskExample.lean). We give a different bound for a partition of transition rows, then apply it to overlapping triples.

### Rooted words

Fix a finite alphabet $V$, a root $r$ and a nonnegative integer matrix $M$ on $V$. Require equal row and column sums at each vertex, with common degree $d_i>0$ and $d_r=1$. Write $W(M)$ for the number of lists $w$ with transition counts $M$ in the string $r,w,r$. The empty list contributes one transition from $r$ to itself. The root degree excludes interior occurrences of $r$.

Partition the rows into $S$ and its complement with $r\notin S$. Choose the rows in $S$ from one of a finite family of arrays indexed by $x$, and the remaining rows from another family indexed by $y$. Write $M(x,y)$ for the resulting table. **Every** combination must meet the degree conditions. Connectivity is unrestricted.

**Row separation theorem.** The matrix $K_{xy}=W(M(x,y))$ has real rank at most $\binom{|V|-1}{|S|}$. In fact, for functions $f_J,g_J$ independent of the tests $u,v$,

$$
 \sum_{x,y}K_{xy}u(x)v(y)=
 \sum_J\left(\sum_x f_J(x)u(x)\right)
       \left(\sum_y g_J(y)v(y)\right),
$$

where $J$ ranges over subsets of $V$ avoiding $r$ with $|J|=|S|$. The factors may be signed. See [the rank and test statements](../../lean/Counting/Complements/MaskLaw.lean).

**Proof.** Use the classical BEST and directed matrix-tree theorems. Replace each transition $i\to j$ by $M_{ij}$ distinct edges. The sole outgoing root edge fixes the first edge of an Euler tour. Forgetting edge labels gives precisely the required words. Indeed, assigning the edges of each type bijectively to their occurrences in $r,w,r$ recovers a tour, and there are $\prod_{ij}M_{ij}!$ such assignments. This also handles loops and parallel edges. See the formal [label count](../../lean/Counting/Complements/MaskLabels.lean) and [word bijection](../../lean/Counting/Complements/MaskPath.lean).

Write $e_i$ for the $i$th unit row. Form $D$ with root row $e_r$ and other rows $\sum_j M_{ij}(e_i-e_j)$. Its determinant counts directed trees into $r$ by expansion along the root row. BEST multiplies this count by $\prod_i(d_i-1)!$ to count labeled tours. Thus $W(M)=\det N$, where row $i$ of $N$ is row $i$ of $D$ multiplied by

$$
 \frac{(d_i-1)!}{\prod_j M_{ij}!}.
$$

Crucially, the entire [normalization](../../lean/Counting/Complements/MaskRows.lean) uses only that row. Disconnected tables give zero.

Split each column of $N$ into its restrictions to the two row groups, padded with zeros. By multilinearity sum the determinants of the matrices $P_J$ retaining the first restriction on columns in $J$ and the second elsewhere. A nonzero permutation term matches $J$ to $S$ and uses the root column for the root row. This proves the [index restriction](../../lean/Counting/Complements/MaskCuts.lean).

For a fixed $J$, if all retained determinants vanish use a zero factor. Otherwise choose a fixed invertible matrix $Q$ with the same zero pattern outside the two retained rectangles. The product $P_J Q^{\top}$ is block diagonal along the row partition. The first block depends only on $x$, the second only on $y$. Multiply their determinants and divide by the constant $\det Q$ to obtain $f_J(x)g_J(y)$. This [factorization](../../lean/Counting/Complements/MaskFactor.lean) yields the test identity by summation and the rank bound by matrix multiplication.

### Overlapping triples with prescribed pair counts

Adjoin a fresh sentinel to a word and read cyclically. Fix the counts of all ordered pairs, including those touching the sentinel. Use only positive-count pairs as states $V$, with $d_{ab}$ their counts. The unique pair starting with the sentinel is the root. Transitions are allowed only from $(a,b)$ to $(b,c)$. They record the triple $(a,b,c)$.

For each middle letter $b$, independently **choose a table** of nonnegative integers $T_b(a,c)$ with row sums $d_{ab}$ and column sums $d_{bc}$, using zero for absent pairs. This describes a Cartesian product of candidate tables. Their probabilities under the word law can be dependent. Indeed a choice may form disconnected cycles.

Divide middle letters into two groups with the second letter of the root in the second group. Let $S$ consist of the states ending in the first group. Every splice is balanced because all transitions leaving $(a,b)$ come from table $T_b$, and all entering $(b,c)$ come from that same table. Both sums are therefore fixed by the margins. A rooted walk in the pair states recovers the word by reading the first component of each state after the root. Overlap and the return to the root force all second components, so this is a bijection. Hence the same rank bound applies to the counts of original words indexed by the two groups of tables. See the [pair encoding](../../lean/Counting/Complements/MaskLift.lean) and [fixed-margin theorem](../../lean/Counting/Complements/MaskBlocks.lean).

For Section 8, single and double contributions are fixed by the pair counts. The remaining contribution at distance $T+k$ is $\sum_{a+b+c=T+k} T_b(a,c)$ with the sentinel excluded. Thus the two groups contribute additively, and their generating weights multiply, even when consecutive triples share two letters. One can apply the test identity with one variable per distance and sum coefficients meeting all the capacities. This is conditional on the pair inventory. The number of inventories and the binomial rank bound may both grow with the alphabet. No asymptotic saving for the full ruler count follows from this bound alone.

## 10. Joint enumeration without fixing adjacent pairs

Fix a multiset of $m$ positive gaps, a threshold $T$, and $0\le 2h<T$. Assume there is at least one ordering with adjacent sums at least $T$. Take the uniform law on these orderings, with **no prescribed pair counts**. We give an exact transfer for the joint law of $M_T,\ldots,M_{T+h}$, using the rows $Y_{j,k}$ of Section 8. Write $q=\lfloor T/2\rfloor$ and $Y_j=(Y_{j,k})_{0\le k\le h}$.

### What must cross a cut

For $h<c\le q$, let $U_c$ be the subword of stages below $c$. In $U_c$ take every available slot of Section 7, including available end slots. Record the ordered pair of its endpoints, keeping only the following values and using zero for any other value or missing endpoint:

$$
 T-c+1,\ldots,T-c+h.
$$

Let $C_c$ count these slot types. Its shape is $(h+1)\times(h+1)$. At most $m+1$ slots contribute.

**Cut theorem.** The conditional law of $(Y_c,\ldots,Y_q)$ given $U_c$ depends only on $C_c$. In particular, for any finite families of real tests $G_x,F_y$, the matrix

$$
 K_{xy}=\mathbb E[G_x(U_c)F_y(Y_c,\ldots,Y_q)]
$$

has rank at most $(m+2)^{(h+1)^2}$. This includes the rows immediately on both sides of the cut. Section 8 gave independence after omitting a strip of rows. Here the strip is retained.

**Proof.** A future row contains no triple, since triples in column $k$ belong to row $k\le h$. A contributing pair in a future row has both entries at least $c$, and their sum is at most $T+h$. Thus both entries lie in $[c,T-c+h]$. Among the letters of $U_c$, the only ones in this interval are precisely the retained high types. All actual adjacencies between two such letters are available slots. Forgetting blocked slots loses no such adjacency, because a blocked slot touches a low, and a low already present is smaller than $c$.

During later insertions keep the available slot counts and the actual edge counts relevant to the future rows. At a free slot with endpoints $a,b$, inserting $x$ removes that slot and that adjacency. It creates the two adjacencies $(a,x),(x,b)$, and creates both new slots if $x$ is high, neither otherwise. Ignore edges with missing or hidden endpoints. An old high hidden by zero exceeds $T-c+h$, so it cannot give a hit with any later letter. A missing endpoint also gives no hit. Slots are chosen with probability equal to their multiplicity divided by the number available. The transition therefore uses no other information about $U_c$.

In Lean the slot counts and actual edge counts act on arbitrary test functions. The [projection](../../lean/Counting/Complements/FrontDecode.lean) discards irrelevant edge counts; the [finite encoding](../../lean/Counting/Complements/FrontTable.lean) and [restoration](../../lean/Counting/Complements/FrontLaw.lean) recover exactly the projected state at the cut. The formal conditional statement tests against every function of $U_c$, so it requires no conditional probabilities on null events. To see the [rank bound](../../lean/Counting/Complements/FrontRank.lean), sum over codes $C$ the outer products with entries $\mathbb E[G_x(U_c)\mathbf 1_{C_c=C}]$ and the corresponding predicted values of $F_y$. There are at most $(m+2)^{(h+1)^2}$ codes.

### A transfer for all the rows

Start just after stage $h$. For $c=h+1,\ldots,q$ run only stage $c$ as above using the code $C_c$. Insert all copies of $T-c$ and then all copies of $c$ if distinct. During this stage the high type $T-c$ adds at most one endpoint label. Each insertion of a low produces permanent mixed pairs. Count those in the band in row $c$. At $c=q$ also count the surviving high-high pairs in the band, even if the stage has no insertions. Before this final stage such pairs can still be split. A zero endpoint cannot take part in a counted high-high pair because the other high is at least $c$.

Before the next stage replace the oldest visible value $T-c+h$ by zero and merge equal slot types. All other labels are retained. When $h=0$ the new high itself is forgotten. This produces $C_{c+1}$ whenever another stage is required. The [one-stage identity](../../lean/Counting/Complements/FrontStep.lean) gives the joint output of row $c$ and the next code against any test of the earlier word.

For real parameters $z_0,\ldots,z_h$ put $f_j(Y_j)=\prod_{k=0}^h z_k^{Y_{j,k}}$. Set $V_{q+1}=1$ and evaluate backwards

$$
 V_c(C)=\mathbb E_C[f_c(Y_c)V_{c+1}(C_{c+1})].
$$

Here the expectation uses just the stage transition. Only reachable codes matter. Then

$$
 \mathbb E\prod_{k=0}^h z_k^{M_{T+k}}
 =\left(\prod_{k=0}^h z_k^{b_{T+k}}\right)
 \mathbb E\left[V_{h+1}(C_{h+1})\prod_{j=0}^h f_j(Y_j)\right].
$$

The last expectation uses the uniform admissible ordering of just the early inventory, whose letters are at most $h$ or at least $T-h$. All later branch counts are deterministic, so each labeled early history has the same number of completions. Forgetting labels gives equal weights because the labeling multiplicity is constant. If $q=h$, this is the entire word, the code is unused and the last row includes the high-high pairs. Otherwise the rows through $h$ are already frozen. Successive application of the one-stage identity proves the formula by [backward induction](../../lean/Counting/Complements/FrontIterate.lean), [early averaging](../../lean/Counting/Complements/FrontSeed.lean) and the [row-sum identity](../../lean/Counting/Complements/FrontPGF.lean).

### Computing the coefficients

The [integer implementation](../../tools/check_frontier.py) propagates counts forwards. For the early average, merge all letters above $T+h$ into one symbol. They cannot contribute to a band sum and are compatible with every letter. If their total multiplicity is $b$, each merged word has $b!/\prod_{a>T+h}b_a!$ expansions. Append one available symbol at a time, checking the adjacency threshold. Retain the remaining inventory, the last two letters, the free-slot table for the completed adjacencies and the distance counters. Include the left boundary at the first append and close the right boundary at the end. An empty word has one slot. Record singles from the inventory, mixed pairs as soon as they occur, and triples at their last letter. Read high-high pairs only from the final surviving slots. These rules make the future updates identical for prefixes with the same data.

For a later insertion multiply by the selected slot multiplicity. After a batch of $b_x$ equal letters divide by $b_x!$, since deleting labeled copies in reverse order recovers their unique history. Empty stages can be skipped by hiding all expired labels before the next occupied stage and always performing the final readout. If a required insertion has no slot the count is zero.

There are at most $3h+2$ early symbols after merging, at most $(h+2)^2$ slot cells within a stage and $h+1$ distance counters. Each counter is at most $m$ since a fixed starting position admits at most one segment of a given sum. This gives $(m+2)^{O((h+1)^2)}$ possible records per step, polynomial in $m$ for fixed $h$. This implementation bound follows from the stated data layout. Lean checks the probability identities and the cut rank, without verifying the Python optimization or a runtime bound.

For $K=6,t=3$ there are $749537153164800$ admissible greedy words at $T=8$. Of these, $738451316526000$ satisfy both $M_8<8$ and $M_9<9$. The calculation leaves the larger distances unrestricted. The narrow band does not reach the growing horizon used for relative enumeration.

## 11. A rank separation between row statistics and the early word

Use the hypotheses and notation of Section 10. Let $R$ be the rank of the joint probability table of $(Y_0,\ldots,Y_{c-1})$ and $(Y_c,\ldots,Y_q)$. Let $R_*$ use $U_c$ in place of the first vector. Equivalently these are the maximum ranks obtained by arbitrary finite families of real tests on the two arguments. Indeed, testing multiplies the table on the left and right by matrices, and indicator tests recover the table.

**Theorem.** For every admissible inventory,

$$
 R\le (m+1)^{3(h+1)} 2^{2(h+1)}.
$$

For every $h,n\ge1$ an inventory of length $8hn+1$ gives $R\ge(n+1)^h$ already for two adjacent rows. Write $d(h)$ for the least nonnegative integer $r$ with $R\le C_h(m+1)^r$ uniformly over all inventories and cuts under consideration. Then $h\le d(h)\le 3(h+1)$. Indeed if $r<h$, the adjacent-row examples would give $(n+1)^{h-r}\le C_h(8h+2)^r$ for arbitrarily large $n$.

For the early word, the least uniform polynomial degree is between $\binom{h}{2}$ and $\binom{h+2}{2}$. In particular its leading term is $h^2/2$. For $h\ge8$ this degree strictly exceeds $d(h)$, since $\binom{8}{2}=28>27$ and the lower bound increases by $h$ at the next step while $3(h+1)$ increases by three. Using $m+2$ instead of $m+1$ changes the prefactor by at most $2^r$, so the two degrees are comparable. This bound allows arbitrary positive gap inventories. It does not imply the same lower bound for the greedy inventory alone.

### Joining runs for the upper bound

Call letters of stage below $c$ early and all others late. If a late letter occurs, decompose each word uniquely as

$$
 P L_1 E_1 L_2 \cdots E_{a-1} L_a S,
$$

where $L$ denotes a nonempty maximal late run, $E$ a nonempty internal early run, and the early prefix $P$ and suffix $S$ may be empty.

At any contact with a late run the early endpoint must be high. An early low is below $c$, and every late letter is at most $T-c$. Use the $h+1$ labels of Section 10 for exposed high endpoints. Label zero also represents an empty prefix or suffix. Every early high is compatible with every late letter, and zero always gives zero band contribution. For a nonzero label and the adjacent late letter we know both the row and the column of any hit.

All early rows are sums over the early pieces. Indeed each pair in them touches an early low and each contributing triple has early low outer letters and an early middle letter. The only late-row contributions internal to early pieces are high-high pairs in row $q$. Record their vector $H$ separately, counting only actual adjacencies within each piece. This avoids counting false adjacencies across deleted runs. Every other late-row contribution is read from a late run and its two labels.

Make two copies of the label set, called starts and ends of early pieces, and add a root $r$. Use the following directed arcs.

* $P$ goes from $r$ to its end label, and $S$ from its start label to $r$.
* Each $E$ goes from its start to its end.
* Each $L$ goes from the end on its left to the start on its right.
* With no late letters use one early loop at $r$ carrying the whole word, even for the empty word. Its contribution to $H$ can still vary with the word.

Group by the two vectors of start and end frequencies and by $H$. Each entry lies between zero and $m$. There are at most $m$ late runs, and a segment of a given sum is unique once its starting position is fixed, by positivity. The two frequency vectors count occurrences of the respective vertices along the trace. Each such occurrence has one incoming and one outgoing arc. Delete vertices of frequency zero and keep the root, of degree one.

For each ordered vertex pair list the pieces on its arcs in traversal order. At a fixed profile take the set of distinct early list systems that occur in admissible words of this profile, and separately the set of distinct late systems. An empty profile contributes nothing. Each early system has the whole early inventory, and each late system the whole late inventory. Evaluate the early test on the sum of its pieces' early rows. Evaluate the late test on the sum of its pieces' late rows including boundary contacts, adding the common $H$ to row $q$ once.

Now pair the two sets freely. At a start vertex the incoming arcs are all late and the outgoing arcs all early. At an end vertex the roles reverse. Thus matching frequencies ensure balance for every pairing. Each exposed early endpoint has already passed the high-letter check before labeling. A zero label can conceal a missing endpoint or an invisible high, but in either case imposes no further restriction and contributes no hit. Hence a new pairing preserves all local rules and both test values. Connectivity is still required.

For a fixed pair of list systems the number of ways to join them is exactly the rooted vertex-trace count of Section 9. Traverse the trace from the root, consuming each list in order. The arc types enforce alternation and the boundary rules enforce admissibility. Conversely the unique run decomposition recovers the trace and each ordered list. Repeated identical pieces give no extra factorial. A disconnected table admits no trace.

The late arcs occupy the end rows of the table and all other rows are early. Thus Section 9 applies with the root on the early side. There are at most $2(h+1)+1$ vertices. Each profile costs at most $2^{2(h+1)}$ rank by the binomial bound. Summing over profiles and dividing by the number of words proves the assertion. This argument gives a rank bound, with no claim that enumerating the lists is efficient.

### Two adjacent rows already require a linear exponent

Fix $h,n\ge1$. Put $T=2h+6$, $p=h+1$, $c=h+2$, and $a_i=h+5+i$ for $0\le i<h$. The cut is just before row $c$. In each word let

$$
 L_i=Y_{p,i},\qquad R_i=Y_{c,i+1}.
$$

These count contacts of $a_i$ with $p$ and $c$ respectively, in either order. Indeed $p,c$ exceed every column index and lie below $q$. Hence triples are excluded, the row fixes the smaller letter and the sum fixes the larger one.

For $x\in\{0,\ldots,n\}^h$ start a word with $T$. Visit the pairs $(i,j)$ with $0\le i<h$ and $0\le j<n$ once each in any fixed order. At each pair append a block of the form

$$
 (u,a_i,u,T,v,T,v,T).
$$

Take $(u,v)=(p,c)$ when $j<x_i$, and $(c,p)$ in the rest. All words have the same inventory, length $8hn+1$ and adjacent sums at least $T$, since $p+a_i=T+i$. They realize $L_i=2x_i$ and $R_i=2(n-x_i)$ simultaneously.

Count all admissible permutations of this inventory with $L=2x$ and $R=2(n-y)$, where subtraction is componentwise. For every permutation, $L_i+R_i\le2n$ because there are $n$ copies of $a_i$, each with at most two neighbours. Thus the count vanishes unless $x\le y$ coordinatewise. In any linear extension this matrix is upper triangular with positive diagonal by the construction. Dividing by the total count preserves rank. Even these two adjacent rows therefore give $R\ge(n+1)^h$.

[RunAdjacent](../../lean/Counting/Complements/RunAdjacent.lean) proves the count matrix rank on the actual set of admissible words. Its determinant proof uses the fact that a permutation decreasing every coordinate weakly must fix every vector, by summing each coordinate over the box.

For $h=2,n=1$, [direct enumeration](../../tools/check_run_rank.py) of the $1039500$ words gives the following matrix, with both indices in lexicographic order:

$$
 \begin{pmatrix}
 7560&7560&7560&1260\\
 0&15120&0&7560\\
 0&0&15120&7560\\
 0&0&0&7560
 \end{pmatrix}.
$$

### The sharp quadratic coefficient for the early word

For fixed $h$, define $e(h)$ as the least nonnegative integer $r$ such that
$R_*\le C_h(m+2)^r$ uniformly over all inventories, thresholds and cuts of Section 10. The constant may depend on $h$. We prove

$$
 \binom{h}{2}\le e(h)\le\binom{h+2}{2}.
$$

**Folding the slot table.** Keep each diagonal count and replace each pair of opposite off-diagonal counts by its sum. The same code predicts every test of the remaining rows. Indeed, a low inserted between $a,b$ records the same two contacts in either order. A high $x$ splits the slot into the unordered slots $\{a,x\},\{x,b\}$ with multiplicity, even when $a=b$. The terminal high-high readout is symmetric. The chance of selecting an unordered slot type is its combined count divided by the total slot count. Thus backward induction works for every terminal test. No symmetry of the early word distribution is needed.

For precision, the [formal induction](../../lean/Counting/Complements/FrontSym.lean) identifies states agreeing on every symmetric slot weight and every symmetric edge weight. Reversing the selected slot preserves this relation after insertion. In particular the expected continuation used as a slot weight is itself symmetric. [The terminal test](../../lean/Counting/Complements/FrontVisible.lean) reads each cell by evaluating the symmetric edge indicator of the prescribed row and sum, then taking the natural-number floor. On a word the result is already an integer. To check that equal folded codes give equivalent states, add the slot-weight sum to the same sum with the indices interchanged. This doubles the answer and uses only the folded entries.

Allow $m+2$ possibilities per diagonal entry and $2m+3$ per off-diagonal sum, even for unreachable codes. The outer-product argument of Section 10 now gives the [bound](../../lean/Counting/Complements/FrontCompact.lean)

$$
 R_* \le (m+2)^{h+1}(2m+3)^{\binom{h+1}{2}}.
$$

This proves the upper bound on $e(h)$. The integer transfer uses this symmetry even inside a stage. In the greedy example $K=8,t=4,h=1$, the largest number of records immediately after a single later insertion falls from $833139$ to $98620$. Both versions give the same $203$ histogram entries. This example concerns the narrow band only.

**A contact inequality.** In any word delete all letters outside some set of early values. Let $a,b$ be distinct retained values and $\ell$ a deleted value. Write $E$ for the number of adjacent pairs in the resulting subword with both endpoints in $\{a,b\}$. Include $aa$ and $bb$. Let $N(\ell,z)$ count contacts of $\ell$ with $z$ in the original word, in either order. Then

$$
 N(\ell,a)+N(\ell,b)\le \#\{\text{copies of }\ell\}+E.
$$

Each copy pays for one contact. For a second contact the two neighbours must both survive. They become adjacent upon deletion, and their original positions determine the intervening copy uniquely. Hence different second contacts use distinct edges, even when those edges share a vertex. The [Lean proof](../../lean/Counting/Complements/RunInside.lean) scans from right to left, retaining one unused unit if the leading letter is $\ell$ without a selected right neighbour.

**A triangular family.** Fix $h\ge2,n\ge1$. Put $T=8h+4$, $c=h+1$, and write $a_i=T-1-i$ and $\ell_i=c+i$ for $0\le i<h$. The $a_i$ and $T$ are early highs. The $\ell_i$ are late lows. Use one coordinate for each $i<j$ and let $X$ range over the box $\{0,\ldots,n\}^{\binom{h}{2}}$.

Start with $T$. For each $i<j$ append $n$ blocks, $X_{ij}$ of the first kind and the rest of the second kind, in any fixed order of block indices:

$$
 (a_i,\ell_i,a_j,T,T),\qquad (a_i,\ell_i,T,a_j,T).
$$

The inventory is independent of $X$, with $m=5n\binom{h}{2}+1$. All adjacent sums meet the threshold since $\ell_i+a_i=T+h$ and $\ell_i+a_j=T+h+i-j>T$ for $i<j$. In the early subword, let $E_{ij}$ count the edges internal to $\{a_i,a_j\}$ as above. For the constructed word $E_{ij}=X_{ij}$. The only such edges are the pairs left by the first kind of block, and every block ends in $T$.

For an arbitrary admissible word of this inventory test $E=X$ against the following late conditions indexed by $Y$ in the same box. For all $i$ require $N(\ell_i,a_i)$ to equal the number of copies of $\ell_i$. For $i<j$ require $N(\ell_i,a_j)=Y_{ij}$. These are cells in row $\ell_i$ at columns $h$ and $h+i-j$, respectively. The row lies strictly above $h$ and below $q$, so no triple contributes and the row fixes the lower endpoint. The contact inequality gives $Y_{ij}\le X_{ij}$ for every coordinate. Each constructed word realizes $Y=X$ since only first-kind blocks place $a_j$ next to $\ell_i$. Thus the joint test matrix is lower triangular in a linear extension of the coordinate order with strictly positive diagonal. In these examples the early rows are all zero.

Consequently $R_*\ge(n+1)^{\binom{h}{2}}$. For instance $h=n=2$ gives the following unnormalized test matrix over $34020$ admissible words:

$$
 \begin{pmatrix}
 540&0&0\\
 1320&960&0\\
 690&960&150
 \end{pmatrix}.
$$

To finish, write $b=\binom{h}{2}$. If $r<b$ and an integer $C$ worked uniformly, then $(n+1)^b\le C(5b+3)^r(n+1)^r$. Taking $n=C(5b+3)^r$ contradicts $b\ge r+1$ for positive $C$. A real constant can always be rounded up. The lower bound is automatic for $h<2$. Thus $e(h)=h^2/2+O(h)$.

### Formal scope

[RunTests](../../lean/Counting/Complements/RunTests.lean) and [FrontCompact](../../lean/Counting/Complements/FrontCompact.lean) use the same uniform average of tests on the early word and the remaining rows. [FrontExponent](../../lean/Counting/Complements/FrontExponent.lean) proves both bounds on the least uniform integer exponent. For the row tests, [RunFibre](../../lean/Counting/Complements/RunFibre.lean) counts the words for fixed ordered lists. [PieceTotal](../../lean/Counting/Complements/PieceTotal.lean) proves the local validity and row identities. [PieceAssembly](../../lean/Counting/Complements/PieceAssembly.lean) regroups the uniform average, so [PieceRank](../../lean/Counting/Complements/PieceRank.lean) can apply the rooted trace bound. [PieceLower](../../lean/Counting/Complements/PieceLower.lean) gives the normalized adjacent-row example. [PieceExponent](../../lean/Counting/Complements/PieceExponent.lean) bounds the least degree and [PieceSeparation](../../lean/Counting/Complements/PieceSeparation.lean) proves strict separation for $h\ge8$. The bounds do not assert a computational lower bound for arbitrary enumeration algorithms or a relative asymptotic formula for the full ruler count.

## 12. A signed transfer with linear dependence on bandwidth in the exponent

**Theorem.** Given an inventory of $m$ positive gaps and $0\le 2h<T$, the entire joint histogram of $(M_T,\ldots,M_{T+h})$ over distinct admissible words can be computed in $(m+2)^{O(h+1)}$ arithmetic operations and storage, uniformly in $T$. The input is a list of gaps or its nonzero multiplicities. Arithmetic on the gap values includes comparisons. The earlier slot implementation has a quadratic dependence on $h$ in its record exponent. Here the linear exponent is an algorithmic bound obtained by a different construction.

### Reducing words to a single cycle

Use a variable $z_k$ per column, multiplying by $z_k$ for each hit at $T+k$. Record single gaps once from the inventory. Declare stages at most $h$ early. Every contributing triple lies wholly within an early run. Indeed both outer gaps are at most $h$ and the middle is at least $T-h$ by admissibility. Four gaps already sum to at least $2T$.

If every letter is early, build the linear word from the empty word by appending any available value once per choice of value. Check the new adjacency and charge the new pair and triple, if present. Store remaining inventory, last two values and column totals. The empty word has weight one. All values above $T+h$ may be merged into one blank. If their total multiplicity is $B$, restore the distinct words by multiplying by $B!/\prod_{x>T+h}b_x!$. There are at most $3h+2$ merged values, from $1,\ldots,h$, $T-h,\ldots,T+h$ and the blank.

The [window recursion](../../lean/Counting/Complements/SignedWindow.lean) works for any inventory with a sorted input list. It generates from right to left, so the two retained values are the first two gaps of the current suffix. More generally, choose $q\ge1$ with $T+h<(q+1)T$ and keep the first $2q$ gaps. Any prefix of length at least $2q+2$ contains $q+1$ disjoint adjacent pairs. Its sum exceeds the horizon. Hence prepending a gap requires only the stored gaps to update every counter, including hits from segments longer than triples. Delete one copy of the selected gap from the inventory. The choices are distinct values, with no multiplicity factor. At exhaustion apply any Boolean test to the counters. Every admissible word has a unique sequence of choices given by its reversal, and each segment is charged exactly when its leftmost gap is added. This proves the recurrence. For the all-early branch take $q=1$.

As a check, take inventory $(2,2,3,3,3,4,4,5)$ with $T=5$ and $h=7$. Among words with $M_5\le2$, the counts for $M_{12}=0,1,\ldots,5$ are $62,188,176,62,14,2$, with no larger values. The window of four gaps agrees with direct enumeration. Retaining only two gaps would give 304 words at zero instead of 62.

For the narrow band with at least one late letter, insert a distinguished blank as a sentinel between the two ends, making a directed circle. It creates no hits or forbidden bonds. Cutting at the sentinel inverts this operation. Contract every maximal early run into one block. A block can run through the sentinel. Its two exposed letters must be high, since an early low is at most $h$ and any late letter is at most $T-h-1$. Enumerate all possible nonempty blocks by the preceding append recursion, retaining the first value too. Group by inventory used, first and last value and internal hit vector. Sum over possible last two values with the prescribed last value. Single gaps are still charged only once globally.

Fix the number $k$ of blocks, between one and the number of late occurrences. Generate an ordered list of $k$ blocks using this table, keeping cumulative inventory, and require the exact early inventory including the sentinel. The order supplies labels, not positions around the circle. Label the late occurrences individually. On these vertices take directed edges from the last value of one vertex to the first of another, treating late vertices as singletons. Prohibit loops, block-to-block edges and inadmissible adjacencies. Each remaining edge carries the weight of its pair. A directed cycle through all vertices gives exactly the required maximal runs. No triple crosses an edge between vertices.

Let $L$ denote the set of late values. After extracting single cycles multiply each coefficient by

$$
 \frac{(B+1)!}{\prod_{x>T+h} b_x!}\,
 \frac{1}{k!\prod_{x\in L} b_x!}.
$$

Indeed the labeled late vertices distinguish all positions in the circle before the blank expansion. Choose one of the $B+1$ blanks as sentinel and distribute the other values. Conversely, after cutting at the distinguished sentinel each original word with $k$ runs has exactly $k!$ assignments of block labels and independently $b_x!$ assignments for each late value. Equal blocks still occupy distinct positions. Perform the division after summing the whole coefficient for this $k$.

### A transfer for weighted directed graphs

The next step works for arbitrary edge weights in a commutative ring. Fix one late vertex as root. Color each vertex ordinary or signed, keeping the root ordinary. Match outgoing to incoming ports of the same color bijectively. Multiply the edge weights, and for the signed permutation on $S$ include the factor $(-1)^{|S|}$ times its sign. Equivalently the signed matching sum is the determinant on $S$ times $(-1)^{|S|}$. For a fixed cycle cover, colors are constant along each cycle. Each cycle of length $l$ away from the root contributes the sum $1+(-1)^l(-1)^{l-1}=0$. The root cycle contributes one. This leaves precisely the desired single cycles.

Expose vertices in a fixed order. For each color keep the unmatched outgoing and incoming ports separately. When a vertex arrives, choose its color, multiplying by minus one if signed. Each of its two ports can match an old opposite port of that color or wait for a future vertex. Use only permitted edges, multiplying by their weights. Waiting ports never match one another later if both have already arrived. This rule gives every complete matching a unique history, since each edge must be chosen at its later endpoint. Accept only empty lists at the end.

To see how to compress this recursion, fix any future coloring. In each color the two old lists have equal length. An old outgoing port is described by its row of weights to future vertices, an incoming one by its column from future vertices, with prohibited edges assigned weight zero. In the remaining matching matrix the old-to-old rectangle is zero. Thus for ordinary ports it suffices to keep the multiplicities of the two sets of types independently. Choosing one of $a$ identical ports gives factor $a$. For signed ports a repeated row or column makes the remaining determinant zero. Keep a sorted set on each side, multiplying by the sign of each sorting permutation, including when types merge. These identities hold for every future coloring and therefore after summing over them.

For clarity, order unmatched signed rows and columns before all future signed vertices, which appear in arrival order. The new signed vertex has index $p$ on both sides if there are $p$ old signed ports on each side, starting at index zero. For a match to old index $i$ multiply by $(-1)^{p+i}$ by cofactor expansion. The terms not using an old port sum to the determinant with those entries set to zero, which is exactly the waiting choice. If both ports match, delete the outgoing match first. The new column then has index $p-1$, so the product of the two original signs needs one extra minus sign. Sort surviving ports only after both choices. This proves the transition by induction on the unprocessed vertices, without a connectivity state.

In particular, if there are at most $d$ types on either side at each cut, the four lists have at most $(N+1)^{2d}4^d$ states for $N$ vertices. This bound counts arithmetic states before storing polynomial coefficients. It needs only equality of continuation rows and columns, with no symmetry assumption on the graph.

### An invariant for the two-port recurrence

Fix a coloring. For either color let $p$ be the number of old unmatched outputs. The number of old unmatched inputs is also $p$, since each vertex creates one of each and each match consumes one of each. Write the residual matrix in the order old ports first, then future vertices in arrival order. Its top left $p$ by $p$ rectangle and its diagonal are zero. Use its permanent in the ordinary color and its determinant in the signed color, keeping the factor $(-1)^{|S|}$ for the signed vertices separately.

Here is a precise recurrence for a matrix of size $p+k$ with $k$ future vertices. When $k=0$ the zero matrix gives one for $p=0$ and zero otherwise. If $p=0<k$, expose the first vertex and leave its ports open. Its diagonal entry was already zero. In every other case expose the vertex at index $p$. Expand its row, retaining the choice to wait by putting zeros in the old columns of that row. In each branch expand the new column, again keeping all terms involving future vertices together by zeroing its entries in the old rows. This follows from the ordinary and signed cofactor identities because deleting the expanded row or column removes all changes to that line. For an ordinary match to one of several identical columns, the contributions coincide. To see this, force that choice by zeroing the other entries in the new row. Swapping two identical original columns exchanges the two forced matrices and preserves their permanents. Transposition gives the corresponding row statement.

With no matches, the zero rectangle grows to side $p+1$. With one match, the waiting port replaces a deleted old port on its side, so the rectangle has side $p$. With two matches its side is $p-1$. In each case the remaining future rows and columns stay in the same relative order, with zero diagonal. The entries of the old rectangle are zero because every new port either matched and disappeared or explicitly forbade every old partner. Each branch now has $k-1$ future vertices. This proves the [recursion](../../lean/Counting/Complements/SignedRun.lean) by induction, including the terminal condition. The sign for two matches at old indices $i,j$ is $(-1)^{p+j}(-1)^{p-1+i}$ in the signed color.

**Summing histories at a cut.** Suppose every history uses the same type alphabet and each future coloring specifies tables for old-to-future, future-to-old and future-to-future weights. Histories may have different numbers of waiting ports. Let $z(a)$ be the two ordinary frequency vectors and the two signed sets of history $a$. Let $\epsilon(a)$ be zero for a signed repetition on either side, and otherwise $(-1)$ to the sum of the two signed inversion counts. Include accumulated weights and previous signs in $w_a$. Write $V(a,c)$ for the product of the two residual matching sums for coloring $c$, and $U(z,c)$ for that product with ports in increasing type order. The outgoing and incoming labels are reordered independently. The zero old rectangle ensures no information about which ports once belonged to the same vertex is required. With arbitrary remaining color weights $b_c$, the [aggregation identity](../../lean/Counting/Complements/SignedAggregate.lean) is

$$
 \sum_a w_a\sum_c b_c V(a,c)
 =\sum_z\left(\sum_{a:z(a)=z}w_a\epsilon(a)\right)\sum_c b_c U(z,c).
$$

Indeed $V(a,c)=\epsilon(a)U(z(a),c)$ for each coloring, so the formula follows by distributivity. A signed repetition gives zero even if the two ports came from vertices with different histories. All equations hold over a commutative ring, in particular for the polynomial weights of the band. The grouping applies at a common cut with common future data. In the block generation phase the remaining inventory and number of blocks still to generate must also be fixed.

### The exact identity behind the contraction

Here is a second way to organize the normalization. It fixes the sentinel before merging large gaps and makes explicit which quantities can be tested locally. Write $D(w)=\prod_x b_x!$ for the multiplicity factorial of an inventory $w$. Fix a set of accepted histogram vectors, for instance a single bin. Let $C(w)$ count the accepted admissible words. For now assume that there is a late letter.

Cut the sentinel block into the early prefix $u$ and suffix $v$ of the linear word. The sentinel vertex has outgoing end $u$ and incoming end $v$. The remaining tokens are nonempty internal early blocks and individual late letters. The sequence of tokens must start and end with a late letter and no two block tokens may touch. These conditions are sufficient for a unique decomposition. Indeed an initial early letter extends the prefix. On prepending a late letter, the old prefix becomes an internal block if nonempty and followed by another late letter. If the old word was entirely early, it becomes the suffix instead. This gives inverse operations to concatenation, including when $u$ or $v$ is empty.

Group the decompositions of all permutations of the inventory by $q=(u,A,v)$, where $A$ is the multiset of remaining tokens. This defines an index set for the identity. The algorithm generates blocks directly. Write $b$ for the multiset of internal blocks and $l$ for the multiset of late letters in $A$. Thus $k=1+|b|$. For each distinct list ordering of $b$, label the occurrences of $l$ in a fixed order and use a separate sentinel vertex. Also sum over the $k$ possible positions of the distinguished block in the block generation order. Renaming the block vertices to put this block first preserves every weight. Denote the resulting sum over signed covers by $G(q)$.

On each arc check the token rule, the internal adjacency conditions of its source and the bond between the last gap of the source and the first of the target. Charge internal pairs and triples of the source plus this bond. At the sentinel the source uses $u$ and the target uses $v$. Check and charge the interior of $v$ once separately. A missing endpoint contributes no check or hit. On a single cycle this counts every pair once. No triple can straddle a block boundary, since each boundary has at least one late endpoint. Single-gap hits come from the fixed inventory. Apply the histogram test to these totals even on disconnected covers. The answer on each such cover is independent of its coloring and cancels exactly.

**From cycles to matrix runs.** For a fixed labeled graph let $M_{ji}$ be the monomial of the arc $i\to j$, or zero for a forbidden arc or loop. Its exponent vector records the charges just described. This indexing matches the determinant expansion by columns. Transposing both blocks gives the outgoing-row convention above, since inversion of the indexing permutation preserves its sign. For root $r$ the polynomial before testing is

$$
 \sum_{S\subseteq V\setminus\{r\}}(-1)^{|S|}
 \det M[S,S]\,\operatorname{per} M[V\setminus S,V\setminus S].
$$

Indeed a pair of permutations of the blocks joins uniquely to a permutation $p$ preserving $S$. Conversely such a permutation restricts uniquely to the two blocks. Any fixed point makes the product zero. The [invariant sets](../../lean/Counting/Complements/SignedColor.lean) are precisely unions of cycles avoiding the root. Each selected cycle of length $d$ contributes $(-1)^d(-1)^{d-1}=-1$. Both empty matrix values are one. Thus all covers with an extra cycle cancel and the [two matrix runs](../../lean/Counting/Complements/SignedMatrix.lean) compute the surviving polynomial. Add the fixed single-gap and $v$ charges to each exponent vector, discard all terms if the interior of $v$ is invalid, and sum the coefficients of accepted vectors. This [additive operation](../../lean/Counting/Complements/SignedPolynomial.lean) requires no factorization of the test over edges.

Read a surviving cycle starting at the sentinel. This is a bijection with linear orders of the remaining labels, since their successors, including the last return to the sentinel, recover the permutation. The ordinary root used for cancellation can independently be the first labeled late occurrence. For a fixed token sequence the multiplicity at any one ordering of $b$ is $D(b)D(l)$, with $D(b)$ counting copies of identical whole blocks. There are $(k-1)!/D(b)$ distinct orderings of $b$. The $k$ choices of distinguished position therefore give exactly $k!D(l)$ labeled realizations. Consequently

$$
 C(w)=\sum_q \frac{G(q)}{k! D(l)}.
$$

The division is exact within each class. For the inventory $y$ obtained by capping gaps at $T+h+1$, the corresponding identity is $C(w)D(w)=C(y)D(y)$. Indeed capping commutes with permuting labeled positions and preserves admissibility and each count in the band. Any segment meeting a capped gap stays above the band. The ratio $D(y)/D(w)$ is $B!/\prod_{x>T+h}b_x!$. If one merges the sentinel as well, the extra choice of which blank was the sentinel contributes $B+1$, recovering the implementation's factor.

### Specializing the order and bounding the work

Expose the blocks first as they are generated. Both ports must wait. Then process the labeled late letters in increasing stage $s$, high $T-s$ before low $s$, choosing the first late occurrence as root. At $2s=T$ there are only highs. A low must match both ports immediately, since no remaining letter can reach $T-s$. All waiting endpoints are therefore high. Every future value is at least $s$, so an endpoint greater than $T-s+h$ is universally compatible and gives no hit. Merge all such endpoints into a blank. Every other waiting high is at least $T-s$. This leaves at most $h+2$ types per side during the late sweep. Skip empty stages.

During block generation there are only $O(h+1)$ endpoint values and inventory counters. The block table can be convolved with each state without retaining the whole list of blocks. There are $h+1$ hit counters. All counters are $O(m+1)$ even for partial covers, since each vertex has at most two ports and each gap starts at most one internal segment of a given sum. The preceding type bound now proves the stated complexity, including the polynomial number of choices of $k$, vertices and matches. Intermediate integer weights have $O((m+1)\log(m+2))$ bits, since even before cancellation a history is specified by orderings, cuts, colors and partial matchings on at most $m+1$ items, with at most factorial expansion factors. This estimate excludes the bit lengths of input gap values.

The [implementation](../../tools/check_signed.py) agrees with brute force on 4801 five-gap instances and with Section 10 on all 533 bins of the 18-gap test and all 75 bins for $K=6,t=3,h=1$. Lean verifies [cycle cancellation](../../lean/Counting/Complements/SignedCover.lean), [weighted extraction and repeated ports](../../lean/Counting/Complements/SignedMatching.lean), and [cofactor steps and reordering](../../lean/Counting/Complements/SignedStep.lean).

For inventories with a late letter, Lean also verifies the [inverse decomposition](../../lean/Counting/Complements/SignedParse.lean), [label factors](../../lean/Counting/Complements/SignedFactor.lean), [sum by class](../../lean/Counting/Complements/SignedContract.lean), [local charges](../../lean/Counting/Complements/SignedHistogram.lean), [full edge sum](../../lean/Counting/Complements/SignedGraph.lean) and [capped identity](../../lean/Counting/Complements/SignedBlank.lean). The formal index set is specified using all permutations, independently of the efficient implementation. The [two-port expansion](../../lean/Counting/Complements/SignedTwo.lean) and [zero-rectangle invariant](../../lean/Counting/Complements/SignedReady.lean) establish the matrix recursion for either color. At a given late cut, [recursive_sweep](../../lean/Counting/Complements/SignedRecursive.lean) proves the aggregation identity for these recursive continuations. It assumes pending endpoints at least $T-s$, future values at least $s$, and loopless future matrices. [The state count](../../lean/Counting/Complements/SignedSweep.lean) counts the ambient port codes with bounded counters. A proof joining the graph sum to the full sequence of compressed cuts, the combined sentinel optimization and the running time still rely on the written argument. The restriction $2h<T$ still prevents substituting the growing horizon of the relative enumeration theorem.
