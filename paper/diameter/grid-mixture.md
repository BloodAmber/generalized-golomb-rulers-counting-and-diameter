# A strict upper bound from two grid widths

For the [normalized diameter constant](grid-constant.md) we have $C(p)\le1$ for $0<p\le1$ and

$$
 C(p)<1\qquad(0<p<1).
$$

More precisely, for every rational $1\le r\le2$, write $s=1+1/(1+p)$ and $m_j=1-p/2+(p/2)r^j$. Then

$$
 C(p)\le m_3/m_2^s.
$$

The argument uses the same feasible pattern weights as the finite LP. It takes a weighted sum of distributions on patterns. No cross distances between patterns are counted at this step. Their control when realizing LP weights as a ruler is part of the [finite construction](grid-program.md).

## One grid

Let $W=NH$ with positive integers $N,H$. In each cell of length $H$ choose a mark uniformly and independently. At a fixed positive distance $d$, the expected number of pairs is at most

$$
 \frac{N}{H^2}\min(H,d).
$$

Indeed, every positive coarse distance occurs at most $N$ times, hence also at most $Nk$ times at distance $k$. Apply the [jitter mean bound](../../lean/Diameter/Grid/CellDual.lean) with powers zero and one, respectively. Delete any mark with a successor one unit away. Each deletion costs a distinct distance-one pair, so the expected loss is at most $N/H^2$. Give each surviving pattern weight equal to its probability times $H^2/N$. This [profile](../../lean/Diameter/Grid/CellProfile.lean) has mass at least $H^2-1$, cost times $W$ equal to $H^3$, and distance rows at most $\min(H,d)$.

For comparison, [CellJitter](../../lean/Diameter/Construction/CellJitter.lean), [CellUniform](../../lean/Diameter/Construction/CellUniform.lean) and [CellOne](../../lean/Diameter/SmallExponent/CellOne.lean) use the power $p$ directly. The mean bound is $Nd^p/H^{1+p}$. Scaling by $H^{1+p}/N$ and trimming adjacent pairs leaves mass at least $M=H^{1+p}-1$. For $H>1$, shrink the weights to mass $M$ and let $N\to\infty$ in the LP upper bound at fixed $H$. This gives $C(p)\le M^{-s}(M+1)H\le(1+1/M)^2$. Let $H\to\infty$.

## Combining the profiles

Take $H=rh$ with $h,H$ positive integers and let $W$ be a multiple of $hH$. Combine the width-$h$ and width-$H$ profiles with coefficients $1-p/2$ and $p/2$, then multiply by $h^p/h$. For $x=d/h>0$ the [row inequality](../../lean/Diameter/SmallExponent/CellChord.lean) is

$$
 (1-p/2)\min(1,x)+(p/2)\min(r,x)\le x^p.
$$

For $x\le1$ this follows from $x\le x^p$. For $x\ge1$ put $z=\min(r,x)$. Then $1\le z\le2$ and $\log z\ge1-1/z\ge(z-1)/2$, so $x^p\ge z^p\ge 1+p(z-1)/2$.

The [combined weights](../../lean/Diameter/SmallExponent/CellBlend.lean) have mass at least $h^{1+p}m_2-h^{p-1}\ge M=h^{1+p}m_2-1$, and their cost times $W$ is $h^{2+p}m_3$. For $M>0$ shrink the weights to mass $M$ and [let the common width tend to infinity](../../lean/Diameter/SmallExponent/CellTwoWidth.lean) with $G^p\ge M$ fixed. This yields

$$
 C(p)\le M^{-s} h^{2+p}m_3
 \le(1+1/M)^2m_3/m_2^s.
$$

Scale $h,H$ by the same positive integer factor tending to infinity. The ratio $r$ stays fixed and $M\to\infty$, proving the [stated bound](../../lean/Diameter/SmallExponent/CellTwoLimit.lean).

## Strict saving

For $p<1$ choose an integer $k>6/(1-p)$ and $r=1+1/k$. Then $r\le2$ and $(1+p)(r^2-1)\le6(r-1)<1-p$. In particular $(1+p)r^2<r+1$, or $r^2+r+1<s(r+1)$. Multiplying by $p(r-1)/2$ gives $m_3-1<s(m_2-1)$. Bernoulli's inequality gives $m_3<m_2^s$.

[Lean proof of strictness](../../lean/Diameter/SmallExponent/CellStrict.lean). Rebuild with `python lean/rebuild.py PATH_TO_MATHLIB CellStrict`.
