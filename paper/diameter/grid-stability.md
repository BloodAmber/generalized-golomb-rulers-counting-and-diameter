# Sensitivity of the diameter constant to the exponent

[Small-exponent limit and global bounds](grid-zero.md)

Let $C(p)$ be the normalized [diameter constant](grid-constant.md). For $0<p<q\le1$ we obtain

$$
 |\log C(q)-\log C(p)|
 \le (q-p)\left[3+(1+1/p)\log\frac5{q-p}\right].
$$

This quantifies the continuity discussed in [van Doorn and Gupta, Section 8](https://arxiv.org/abs/2612.08564). The estimate deteriorates near zero. The [Lean theorem](../../lean/Diameter/Grid/CellStability.lean) has only the three restrictions on $p,q$ above. To use the LP brackets without any hypothesis on an external capacity sequence, [CellCompare](../../lean/Diameter/Grid/CellCompare.lean) specializes them to $\lfloor d^p\rfloor$ and $\lfloor d^q\rfloor$.

## Comparing programs

Write $L_r(M)=L_r(W,M)$ at fixed width $W$, $a_r(M)=M^{-1-1/(1+r)}$ and $B_r(M)=(W+G)a_r(M)L_r(M)$. Let $R=W^{q-p}$. For $M\ge1$,

$$
 L_q(M)\le L_p(M),\qquad R L_p(M/R)\le L_q(M).
$$

The first inequality follows by enlarging all capacities. For the second, divide every weight of a feasible $q$-program by $R$. Each nonzero constraint has $k<W$ and $k^q/R\le k^p$, and the mass becomes $M/R$. Take infima without assuming attainment. This use of the finite row range is essential.

We have $a_p(M)\le a_q(M)\le M^{q-p} a_p(M)$ since $1/(1+p)-1/(1+q)\le q-p$. Also $a_p(M/R)\le R^2 a_p(M)$, so [the two upper endpoints](../../lean/Diameter/Grid/CellSensitivity.lean) satisfy

$$
 B_q(M)\le M^{q-p} B_p(M),\qquad B_p(M/R)\le R B_q(M).
$$

Suppose $M\le G^p$, $M\le W$, $M+5\le tM$ and $W+G\le tW$ for $t>1$. The [precision theorem](../../lean/Diameter/Grid/CellPrecision.lean) gives $B_r(M)\le t^3 C(r)$ at both exponents. The upper bound $C(p)\le B_p(M/R)$ requires only $0<M/R\le G^p$ and positive integer widths. Consequently

$$
 C(q)\le M^{q-p}t^3 C(p),\qquad C(p)\le W^{q-p}t^3 C(q).
$$

Take logarithms, use positivity and $\log t\le t-1$, and obtain the [common bound](../../lean/Diameter/Grid/CellModulus.lean) $(q-p)\log W+3(t-1)$.

## Eliminating the width

For any $0<\delta\le1$ take $t=1+\delta$, $M=5/\delta$, $G=\lceil M^{1/p}\rceil$ and $W=\lceil G/\delta\rceil$. These satisfy the hypotheses. Each rounding increases its argument by a factor at most two, so $W\le 4M^{1/p}/\delta\le M^{1+1/p}$. The resulting estimate holds for every such $\delta$. Taking $\delta=q-p$ proves the displayed theorem.

Rebuild with `python lean/rebuild.py PATH_TO_MATHLIB CellStability`.
