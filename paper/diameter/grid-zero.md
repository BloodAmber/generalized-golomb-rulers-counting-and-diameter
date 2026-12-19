# The small-exponent limit

[First-order asymptotics at zero](grid-first-order.md)

The [two-grid upper bound](grid-mixture.md) improves the binary-pattern estimate to $C(p)<1$ throughout $0<p<1$.

For the [normalized ruler diameter constant](grid-constant.md) we have

$$
 \lim_{p\downarrow0} C(p)=1,\qquad
 \frac{p^{p/(1+p)}}{1+p}\le C(p)\le 4^{p/(1+p)}
 \quad(0<p\le1).
$$

The [limit](../../lean/Diameter/SmallExponent/CellZero.lean) and [power bounds](../../lean/Diameter/SmallExponent/CellPowerBound.lean) are checked separately. The limit in the number of marks is taken first, for fixed positive exponent. No assertion about a varying exponent or a fixed integer multiplicity at $p=0$ is needed.

Write $a_p(M)=M^{-1-1/(1+p)}$ and $L=L_p(W,M)$. We use the finite LP bounds

$$
 Wa_p(M+5)L\le C(p)\le (W+G)a_p(M)L,\qquad G^p\ge M.
$$

## Binary patterns

From a uniform binary string of length $W+1$, take the pattern of starting positions of the word 10. Consecutive positions cannot both be selected. Each of the $W$ positions has probability $1/4$ of selection. Positions separated by at least two use disjoint bits, so each such pair has probability $1/16$ of joint selection. For each distance there are at most $W$ candidates, and hence at most $W/16$ expected pairs. Give each pattern weight $16/W$ times its probability. The mass is four and each positive-distance row is at most $1\le k^p$. Thus $L_p(W,4)\le16/W$. Fix $G$ with $G^p\ge4$ and let $W\to\infty$. This gives $C(p)\le16a_p(4)=4^{p/(1+p)}$.

Lean checks [the bit probabilities](../../lean/Diameter/Construction/CellBits.lean), [the pair sum](../../lean/Diameter/Construction/CellCoin.lean), [the weights](../../lean/Diameter/Construction/CellCoinUpper.lean) and [the width limit](../../lean/Diameter/Grid/CellEdge.lean).

## Shifted intersections

For a pattern $P$ let $Z_P(z)$ count the shifts $0\le u<T$ for which $z\in P+u$, where $T$ is a positive integer and $0\le z<W+T$. For feasible weights of mass $M$ and cost $V$ the weighted first moment summed over $z$ is $H=TM$. The weighted second moment is at most $A=T(M+TT^p)$. Indeed the diagonal shifts contribute exactly $TM$. For $v<u$ the intersection size is precisely $r_P(u-v)$. Each off-diagonal term therefore contributes at most $T^p$ after weighting. We use the upper bound $T^2$ for the number of off-diagonal terms.

Sum $(HZ_P(z)-A)^2$ over all $z$ and patterns with the given weights. Nonnegativity implies $H^2\le (W+T)AV$. Thus

$$
 L_p(W,M)\ge \frac{(TM)^2}{(W+T)T(M+TT^p)}.
$$

Letting $W\to\infty$ for fixed $M,T$ in the LP lower bound gives

$$
 C(p)\ge a_p(M+5)\frac{M^2}{M/T+T^p}.
$$

First let $p\downarrow0$ on the right, then $T\to\infty$, then $M\to\infty$. The successive lower bounds for the lower limit are $M^2/((M+5)^2(M/T+1))$, $M^2/(M+5)^2$, and one. Together with the binary patterns this proves the endpoint limit.

For the explicit lower estimate, fix $p$ and set $M=pT^{1+p}$. We have $a_p(M)\le(1+5/M)^2a_p(M+5)$ and $a_p(M)M^2=M^{p/(1+p)}$. Consequently $p^{p/(1+p)}/(1+p)\le(1+5/M)^2 C(p)$ for every positive integer $T$. Let $T\to\infty$.

Lean checks [the intersection identity](../../lean/Diameter/Grid/CellShift.lean), [the diagonal and off-diagonal sums](../../lean/Diameter/Grid/CellMoment.lean), [the square estimate](../../lean/Diameter/Grid/CellPacking.lean) and [successive limits](../../lean/Diameter/SmallExponent/CellSmallLower.lean). Rebuild with `python lean/rebuild.py PATH_TO_MATHLIB CellPowerBound`.
