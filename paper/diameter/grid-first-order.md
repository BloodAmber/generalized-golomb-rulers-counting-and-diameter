# The first correction to the diameter constant at zero

[Stronger remainder of order $p$](grid-linear-error.md)

Let $C(p)$ denote the [normalized minimum diameter constant](grid-constant.md) for integer rulers with capacity $f(d)\sim cd^p$, where $c>0$ and $0<p\le1$. Thus $D_f(n)/(n(n/c)^{1/(1+p)})\to C(p)$ for fixed $p$. We prove

$$
 \boxed{\displaystyle\lim_{p\downarrow0}
 \frac{1-C(p)}{p\log(1/p)}=1.}
$$

More precisely, write $L=\log(1/p)$. Whenever $L\ge1$ and $8pL\le1$,

$$
 \frac p{1+p}(L-\log L-\log 8)-2p
 \le -\log C(p)\le pL+p.
$$

[Point-set statement in Lean](../../lean/Diameter/SmallExponent/CellRulers.lean) · [Lean limit theorem](../../lean/Diameter/SmallExponent/CellFirstOrder.lean) · [Finite logarithmic inequalities](../../lean/Diameter/SmallExponent/CellLogBounds.lean)

[Van Doorn and Gupta, Section 8](https://arxiv.org/abs/2612.08564) discuss the existence and continuity of the limit and the question of its value for small positive exponents. The result here quantifies the departure from the [right limit one](grid-zero.md). All limits in $p$ concern the asymptotic constant after taking the number of marks to infinity. We make no uniform claim for an exponent depending on the number of marks.

## 1. A bound from several samples per cell

Fix $p$. Choose a positive integer $m$ and a real cutoff $a>0$ such that

$$
 2pm\le1,\qquad -pm\log a\le1/2,\qquad 2am\le1/2.
$$

We claim

$$
 \log C(p)\le-\frac p{1+p}\log m+8am. \tag{1}
$$

The gain comes from placing $m$ independent samples in each cell. Among ordered pairs of sample indices, a fraction $1/m$ use the same index. This part of the distance count is smaller at short distances. We use this saving above the cutoff and delete close marks below it.

### Pair counts and repeated marks

Take an integer $h$ with $ah>2$, set $T=\lceil ah\rceil$ and divide $[0,Nh)$ into $N$ cells of length $h$. Independently for each cell and each index $1\le i\le m$, take one uniform integer in that cell. Write $A_i$ for the set of choices with index $i$, and $A=\bigcup_i A_i$. Let $r_B(d)$ count pairs of marks in $B$ at positive distance $d$.

For two distinct indices the expected number of $x\in A_i$ with $x+d\in A_j$ is at most $N/h$, including at $d=0$. Indeed each of the $N$ points of the first sample has conditional probability at most $1/h$ of a match. For the same index and $d>0$ the expected count is at most $(N/h)\min(1,d/h)$ by the [one-cell estimates](grid-mixture.md). For any realized samples, every positive-distance pair in the union occurs in at least one ordered pair of index sets. Duplications reduce its count in the union. Thus

$$
 \mathbb E r_A(d)
 \le \frac{mN}{h}\bigl(m-1+\min(1,d/h)\bigr)
 \le\frac{m^2N}{h}.
$$

To bound the number of distinct marks, use the fact that a position sampled $j\ge1$ times contributes $j(j-1)$ ordered overlaps, covering the loss of $j-1$ marks. Hence $\mathbb E|A|\ge mN-m(m-1)N/h$. These estimates require no independence between pair counts. Lean verifies [cross-index probabilities](../../lean/Diameter/Construction/CellCross.lean), [union counting](../../lean/Diameter/SmallExponent/CellMultiSet.lean), [averaging](../../lean/Diameter/Grid/CellLayerAvg.lean) and [both moment bounds](../../lean/Diameter/Grid/CellLayerCount.lean).

### Deletion and all remaining distances

Delete each mark of $A$ that has a later mark at distance less than $T$, obtaining $B$. At most $\sum_{1\le d<T}r_A(d)$ marks are deleted. Since $T+1\le2ah$, the [retained mass](../../lean/Diameter/Grid/CellLayerTrim.lean) satisfies

$$
 \mathbb E|B|\ge mN-(T+1)m^2N/h\ge \theta mN,
 \qquad \theta=1-2am\ge1/2.
$$

There are no remaining distances below $T$. For $d\ge T$ put $x=d/h\ge a$. We have

$$
 m-1+\min(1,x)\le m x^p.
$$

For $x\ge1$ this is immediate. Otherwise $x^p\ge1+p\log x$. If $x\le1/2$, then $-pm\log x\le-pm\log a\le1/2\le1-x$. For $1/2\le x\le1$ use $-\log x\le1/x-1\le2(1-x)$ and $2pm\le1$. Thus every positive-distance row satisfies

$$
 \mathbb E r_B(d)\le b d^p,\qquad b=m^2 N/h^{1+p}.
$$

### Conversion to diameter

The outcomes $B$ are patterns of width $W=Nh$ with no consecutive marks. Weight each by its probability divided by $b$. The weights have cost $1/b$ and mass at least $M=\theta h^{1+p}/m$. Shrink them to mass exactly $M$. The [program rows](../../lean/Diameter/Grid/CellLayerLP.lean) remain feasible. For fixed $m,a,h,p$, fix an integer $G$ with $G^p\ge M$ and let $N\to\infty$ in the [LP upper bound](grid-constant.md). With $s=1+1/(1+p)$ this gives

$$
 C(p)\le M^{-s}\frac{h^{2+p}}{m^2}
 =\theta^{-s}m^{-p/(1+p)}.
$$

As $-\log\theta\le1/\theta-1\le4am$ and $s\le2$, this proves (1). See [the width limit](../../lean/Diameter/SmallExponent/CellMany.lean) and [the logarithmic bound](../../lean/Diameter/SmallExponent/CellManyLog.lean).

## 2. Choosing the number of samples

Use $a=p^2$ and $m=\lfloor1/(4pL)\rfloor$. Since the number being rounded is at least two,

$$
 \frac1{8pL}\le m\le\frac1{4pL}.
$$

Then $2pm\le1/(2L)$, $-pm\log a=2pmL\le1/2$ and $8am\le2p/L\le2p$. The hypotheses of (1) hold. Using $\log m\ge L-\log L-\log8$ yields the stated lower bound on $-\log C(p)$. The opposite bound follows from the [shifted-intersection inequality](grid-zero.md) $C(p)\ge p^{p/(1+p)}/(1+p)$ and $\log(1+p)\le p$.

Finally $L\to\infty$ and $pL\to0$, so the parameter restrictions hold eventually. Dividing the logarithmic inequalities by $pL$ gives limit one. The inequalities $-C(p)\log C(p)\le1-C(p)\le-\log C(p)$ and $C(p)\to1$ finish the proof.

The point-set statement makes the quantifiers explicit. For every $\varepsilon>0$ and all sufficiently small positive $p$, for every $c>0$ and every capacity sequence with the stated asymptotic, all sufficiently large $n$ admit a normalized optimal ruler $A$ of size $n$ with

$$
 \left|\frac{1-\operatorname{diam}(A)/(n(n/c)^{1/(1+p)})}{p\log(1/p)}-1\right|<\varepsilon.
$$

The size threshold can depend on $p,c,f,\varepsilon$. This follows by applying the diameter limit at fixed $p$ to the open interval of radius $\varepsilon$ around one and using attainment of the minimum.

Rebuild the Lean dependency chain with `python lean/rebuild.py PATH_TO_MATHLIB CellRulers`.

[Fixed version and Lean sources](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/79780814040f2791625c1598d502faa466c26a8f) · [BibTeX](../../CITATION.bib)
