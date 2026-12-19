# A lower bound for the linear remainder

For the [normalized diameter constant](grid-constant.md), put
$B(p)=(C(p)-1-p\log p)/p$. The [linear error estimate](grid-linear-error.md)
bounds this ratio near zero. We improve its lower bound to

$$
 B(p)\ge\frac{1-2p-p^2}{(p+1)(p+2)}\quad(0<p\le1),
 \qquad \liminf_{p\downarrow0}B(p)\ge\frac12.
$$

The limit in the number of marks is taken first. This estimate leaves open
whether $B(p)$ converges.

## Keeping each shift distance

Use the [finite program](grid-program.md) of width $W$ with feasible weights
$w_P$, mass $M>0$ and cost $L=\sum_P w_P$. Fix a positive integer $T$.
For each pattern $P$, count the translates $P+u$, $0\le u<T$, covering
each site in the interval of length $W+T$. The weighted sum of these counts
is $TM$. Write $Q$ for the weighted sum of their squares, squaring separately
for each pattern and site. Weighted Cauchy gives $(TM)^2\le (W+T)LQ$.

Equal shifts contribute $TM$ to $Q$. For $v<u$ the overlap counts pairs
at distance $u-v$, so its weighted sum is at most $(u-v)^p$ by that row
of the program. Thus [the second moment](../../lean/Diameter/SmallExponent/ShiftMoment.lean) satisfies

$$
 Q\le TM+2\sum_{0\le v<u<T}(u-v)^p
 \le T(M+T^{p+1}A_T),\qquad
 A_T=\frac{2}{(p+1)(p+2)}+\frac{2}{(p+1)T}.
$$

Indeed the inner sum is at most $u^{p+1}/(p+1)+u^p$.
Summing these terms uses $\sum_{u<T}u^a\le T^{a+1}/(a+1)$ for $a>0$.
See [the triangular sum](../../lean/Diameter/SmallExponent/ShiftTriangle.lean).

## Passing to the constant

Put $s=1+1/(p+1)$. Apply the finite program lower bound with the
infimum of costs and let $W$ grow at fixed $T,M$. The factor
$W/(W+T)$ tends to one, giving [the packing estimate](../../lean/Diameter/SmallExponent/ShiftPacking.lean)

$$
 C(p)\ge\frac{(M+5)^{-s}M^2}{M/T+T^p A_T}.
$$

Take $M=bT^{p+1}$ for fixed $b>0$. Since $s\le2$, multiplying the
inequality by $(1+5/M)^2$ allows replacement of $(M+5)^{-s}$ by
$M^{-s}$. Cancel $T^p$ and let $T$ grow to obtain [the bound](../../lean/Diameter/SmallExponent/ShiftLower.lean)

$$
 C(p)\ge \frac{b^{p/(p+1)}}{b+2/((p+1)(p+2))}.
$$

Choose $b=p$ and write $D=p+2/((p+1)(p+2))$. As $\log p\le0$,

$$
 C(p)-1\ge\log C(p)\ge\frac{p}{p+1}\log p-\log D
 \ge p\log p+1-D.
$$

Dividing $1-D$ by $p$ gives the stated rational expression.
[The Lean proof](../../lean/Diameter/SmallExponent/ShiftSecond.lean) concludes that for every $y<1/2$,
all sufficiently small positive $p$ satisfy $B(p)>y$.
