# A finite linear programming formula for the power-law ruler constant

[Linear remainder in the endpoint expansion](grid-linear-error.md)

[First-order asymptotics at zero](grid-first-order.md)

[Two-grid upper bound](grid-mixture.md)

[Small-exponent limit and global bounds](grid-zero.md)

[Quantitative stability under changes of exponent](grid-stability.md)

For $0<p\le1$, $c>0$ and any integer-valued nonnegative capacity $f(d)\sim cd^p$, write $D_f(n)$ for the least diameter of an $n$-element integer set in which each positive difference $d$ occurs at most $f(d)$ times. Translation puts the first mark at zero. No monotonicity or convergence rate is required.

[Van Doorn and Gupta, Section 8](https://arxiv.org/abs/2612.08564) state that the normalized limit exists and is continuous in the sublinear exponent, and ask about its value. We give a variational formula with finite two-sided approximations. Our proof establishes existence independently. The [greedy formula near one](sublinear.md) gives a simpler evaluation in its narrower range.

## Theorem

Let $q=1+p$ and $s=1+1/q$. For a positive integer $W$, list the subsets $P$ of $\{0,\ldots,W-1\}$ with no consecutive elements. Write $r_P(k)$ for the number of pairs of marks in $P$ at distance $k$. For real $M>0$ define the finite linear program

$$
 L_p(W,M)=\inf\left\{\sum_P w_P:
 w_P\ge0,\quad\sum_P |P|w_P=M,\quad
 \sum_P r_P(k) w_P\le k^p\quad(1\le k<W)\right\}.
$$

Then

$$
 \lim_{n\to\infty}\frac{D_f(n)}{n(n/c)^{1/q}}
 = C(p) = \sup_{M>0,\,W\ge1}\frac{W L_p(W,M)}{(M+5)^s}.
$$

For any positive integer $G$ with $G^p\ge M$, put $L=L_p(W,M)$. One LP value gives both endpoints

$$
 0< A=\frac{WL}{(M+5)^s}\le C(p)\le B=\frac{(W+G)L}{M^s}.
$$

For any $t>1$, choosing $M+5\le tM$ and $W+G\le tW$ ensures $B\le t^3 A$. For instance take $M=5/(t-1)$, then $G=\lceil M^{1/p}\rceil$ and $W=\lceil G/(t-1)\rceil$. Thus the relative uncertainty can be made arbitrarily small. The statement concerns exact LP values. It gives no rate in $n$ under the unquantified hypothesis on $f$, and enumerating the patterns can be prohibitively expensive. It gives no elementary closed form in general.

## Proof

The singleton pattern at zero gives $L\le M$, and $|P|\le W$ gives $L\ge M/W$. Distances at least $W$ give identically zero rows. We use the two [finite grid inequalities](grid-program.md). Keep $M,W,G$ fixed while $n$ tends to infinity. Write $z=(n/c)^{1/q}$, $X_n=D_f(n)/(nz)$. For a fixed $u>0$ and mass parameter $H>0$ take

$$
 h=\lceil uH^{-1/q}z\rceil,\qquad b=c/u^p,\qquad R=bh^{1+p}.
$$

Then $h/z\to uH^{-1/q}$ and $R/n\to u/H$. In particular, for fixed real $V,E,J$,

$$
 \frac{RV-E}{n}\longrightarrow\frac{uV}{H},
 \qquad
 \frac{(RV-E)Jh}{nz}\longrightarrow u^2 H^{-s}VJ.
$$

**Construction.** Choose $u>1$ and $H=M$. For any feasible weights of mass $M$ and cost $V$, pick $b<c'<c$. Eventually $f(d)\ge c'd^p$ for every $d\ge h$. Fix a tilt $\lambda>0$ small enough that $\delta=\lambda c'-(e^\lambda-1)b>0$ and use $a=\delta h^p/4$. The exponential condition in the finite upper bound follows from $h^{p+2}\exp(-\delta h^p/4)\to0$. With $E_W=\sum_P|P|$ fixed, $(RM-E_W)/n\to u>1$. Thus a ruler exists for every sufficiently large $n$, and a least diameter is attained by well-ordering. The finite bound gives $X_n\le RV(W+G)h/(nz)$. Every number above $B$ is eventually an upper bound, since we can first take $V$ sufficiently close to the infimum and then $u$ sufficiently close to one.

**Compression.** Choose $0<u<1$ and $H=M+5$. Now $b>c$, so eventually the upper envelope $bd^p$ holds for $d\ge h$. A fixed $D\ge0$ covers all exceptional small distances via $f(d)\le bd^p+D$. As $2^p\le2$ and $2D\le bh^p$ eventually, deletion costs at most

$$
 2h\big(b(2h)^p+D\big)\le5R.
$$

Since $R(M+5)/n\to u<1$, the finite lower bound gives $X_n\ge(RL-2)Wh/(nz)$ eventually. Taking $u$ sufficiently close to one shows every number below $A$ is eventually a lower bound.

**Common limit.** Any lower endpoint is at most any upper endpoint, even from different programs. Otherwise a number strictly between them would eventually be both strictly above and strictly below $X_n$. The supremum $C(p)$ is therefore finite, positive and bracketed as claimed. The width ratio is

$$
 B/A=(1+G/W)(1+5/M)^s\le t^3
$$

under the stated choices, since $s\le2$. For any $y>C(p)$ take $t>1$ so close to one that $t^3 C(p)<y$. Then $B\le t^3 A\le t^3 C(p)<y$ for a corresponding program. For $y<C(p)$ some lower endpoint exceeds $y$. These two eventual bounds prove convergence.

## Lean references

* [Program bounds](../../lean/Diameter/Grid/CellValues.lean), [eventual construction](../../lean/Diameter/Grid/CellDecay.lean), [eventual compression](../../lean/Diameter/Construction/CellTrim.lean).
* [Scale limits](../../lean/Diameter/Construction/CellScale.lean), [scale parameter tuning](../../lean/Diameter/Construction/CellTune.lean), [strict endpoint estimates](../../lean/Diameter/Grid/CellEndpoints.lean) and [passage to the infimum](../../lean/Diameter/Grid/CellBracket.lean).
* [Width control](../../lean/Diameter/Construction/CellWidth.lean), [supremum and diameter limit](../../lean/Diameter/Grid/CellConstant.lean), [explicit and arbitrary precision](../../lean/Diameter/Grid/CellPrecision.lean).

Lean writes $H^{-s}$ as $(1/H)^{1/(p+1)}/H$. The final theorem uses the original point-set minimum. The LP definition indexes every positive distance, with the redundant rows vanishing by [finite row reduction](../../lean/Diameter/Grid/CellFinite.lean). Run `python lean/rebuild.py PATH_TO_MATHLIB CellFinite` to rebuild the dependency chain.

[Fixed revision with Lean sources](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/7ccbaabe731a3a1b49cfb19e7dfe07ba18b87623) · [BibTeX](../../CITATION.bib)
