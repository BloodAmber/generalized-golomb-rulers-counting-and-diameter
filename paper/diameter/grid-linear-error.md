# A linear remainder for the first correction at zero

Let $C(p)$ be the [normalized diameter constant](grid-constant.md). We improve the remainder in the [first-order argument](grid-first-order.md) by mixing distributions with different numbers of samples per cell. For $0<p\le1/48$ we obtain

$$
 p\log(1/p)-216p \le 1-C(p)\le p\log(1/p)+p .
$$

In particular $C(p)=1-p\log(1/p)+O(p)$. The constant 216 is conservative. For most exponents the [strict upper bound](grid-mixture.md) gives a better numerical guarantee that $1-C(p)>0$. The result here concerns the order of the remainder.

[Lean theorem](../../lean/Diameter/SmallExponent/CellLinearError.lean) · [Logarithmic estimate](../../lean/Diameter/SmallExponent/CellHarmonicBound.lean)

## 1. Patterns at equal average density

Fix $6\le K\le1/(8p)$ integral and set $W=N K! K$ for a positive integer $N$. For each $m=1,\ldots,K$ divide the width into $J=W/(mK)$ cells of length $h=mK$. Within each cell take $m$ independent uniform integer marks, independently between cells. Form the union and delete each mark having a successor one unit away. Denote the resulting random pattern by $P_m$.

Put $x=d/K$ for positive integer $d$ and define

$$
 D_m(x)=\frac{1-\min(1,x/m)}{m}.
$$

The [multi-sample estimates](../../lean/Diameter/Grid/CellLayerCount.lean) imply

$$
 \mathbb E|P_m|\ge(1-3/K)W/K,\qquad
 \mathbb E r_{P_m}(d)\le \frac{W}{K^2}\bigl(1-D_m(x)\bigr).
$$

Indeed the untrimmed count before collisions is $mJ=W/K$. The expected loss from collisions is at most $m(m-1)J/h$ and the bound for deleting short distances with cutoff two is $2m^2J/h$. Together these cost at most $3W/K^2$. For the distance count, use $mJ/h$ times $m-1+\min(1,d/h)$ before deletions. This proves both bounds, including the effects of repeated samples. The [common-width lemma](../../lean/Diameter/SmallExponent/CellMenu.lean) uses $m\mid K!$ to ensure each grid fits exactly.

## 2. A mixture covering all distances

Use $P_1$ with weight $1/2$ and each $P_m$, including $P_1$, with weight $1/(2K)$. The total weight is one. This is a distribution over patterns, so costs, masses and distance counts average linearly. Define

$$
 D(x)=\tfrac12 D_1(x)+\frac1{2K}\sum_{m=1}^K D_m(x).
$$

We claim $1-D(x)\le (4x/K)^p$ whenever $xK\ge1$. It suffices to bound $p\log(K/(4x))$ by $D(x)$ since $e^u\ge1+u$.

For $x\ge1/2$ we have

$$
 \log(K/(4x))\le4\sum_{m=1}^K D_m(x).
$$

For $K\le4x$ the claim follows by nonnegativity. At each integer step $m>4x$, $m\ge3$ and the increase $\log(m/(m-1))$ is at most $1/(m-1)\le 2/m\le4D_m(x)$. The bound now follows from $8pK\le1$.

For $x<1/2$ the first term of $D$ is at least $1/4$. Since $4x\ge1/K$, we have $p\log(K/(4x))\le2p\log K\le2pK\le1/4$.

See [the harmonic inequality](../../lean/Diameter/SmallExponent/CellHarmonic.lean) and [the averaged weights](../../lean/Diameter/SmallExponent/CellAverage.lean).

## 3. Normalization

Set $B=(K^2/4)^p$ and $\theta=1-3/K$. The mixture has every row at most $Wd^p/(K^2B)$. Multiply its weights by $K^2B/W$. The mass is at least $M=\theta KB$ and the cost is $K^2B/W$. Shrink to mass $M$. Thus $L_p(W,M)\le K^2B/W$ by [CellHarmonicLP](../../lean/Diameter/SmallExponent/CellHarmonicLP.lean).

Fix an integer $G$ with $G^p\ge M$ and let $N\to\infty$ in the [finite program upper bound](grid-constant.md). Writing $s=1+1/(p+1)$, this gives

$$
 C(p)\le M^{-s}K^2B=\theta^{-s}(4/K)^{p/(p+1)}.
$$

Since $\theta\ge1/2$, we have $-\log\theta\le1/\theta-1\le6/K$. Hence

$$
 \log C(p)\le\frac p{p+1}(\log4-\log K)+12/K.
$$

## 4. Explicit error

Take $K=\lfloor1/(8p)\rfloor$. Then $K\ge6$ and $1/(16p)\le K\le1/(8p)$. Write $L=\log(1/p)$. We have $pL\le1$ and $pL^2\le4$ by applying $\log u\le u-1$ to $1/p$ and $1/\sqrt p$. Using $\log4+\log16\le18$ and $12/K\le192p$ yields

$$
 pL-211p\le-\log C(p)\le pL+p,
$$

where the right inequality follows from [shifted intersections](grid-zero.md). In detail $p(18-L)/(1+p)\le19p-pL$ since $pL\le1$.

Finally write $C=C(p)$. The inequalities $-C\log C\le1-C\le-\log C$ give $(1-C)pL\le(pL+p)pL\le5p$. Since $C\le1$ by [CellOne](../../lean/Diameter/SmallExponent/CellOne.lean),

$$
 1-C\ge C(pL-211p)\ge pL-216p.
$$

The other side follows from $1-C\le pL+p$. Rebuild with `python lean/rebuild.py PATH_TO_MATHLIB CellLinearError`.

[Versioned source tree](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/tree/85a5ffbd5688dda8d286bea232ac9191db74c63f) · [BibTeX](../../CITATION.bib)
