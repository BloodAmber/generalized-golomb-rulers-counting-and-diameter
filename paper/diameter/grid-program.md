# Finite bounds on ruler diameter from one linear program

Write $r_A(d)$ for the number of pairs $x<y$ in a finite set of nonnegative integers with $y-x=d$. A ruler obeys $r_A(d)\le f(d)$ for all distances. Let $D_f(n)$ denote the least diameter of an admissible $n$-point ruler when one exists. These bounds use only finite hypotheses. The [asymptotic formula](grid-constant.md) uses both bounds.

## Program

Fix $0<p\le1$, positive integers $W,h$, and $M>0$. Use every subset $P$ of $[0,W)\cap\mathbb Z$ with successive marks at least two apart, including the empty pattern. For nonnegative weights $w_P$ put

$$
 C(w)=\sum_P w_P,\qquad m(w)=\sum_P |P|w_P,\qquad E_W=\sum_P |P|.
$$

Let $L$ be the infimum of $C(w)$ subject to $m(w)=M$ and
$\sum_P w_P r_P(k)\le k^p$ for every positive $k$. Only $k<W$ can contribute. The singleton at zero with weight $M$ is feasible. Set $R=bh^{1+p}$ for $b>0$.

## Lower bound

Suppose an admissible ruler of size $n\ge1$ exists. Assume $f(d)\le bd^p$ for $d\ge h$ and $f(d)\le bd^p+D$ for all positive $d$, with $D\ge0$. Then

$$
 n\ge RM+2h\big(b(2h)^p+D\big)
 \quad\Longrightarrow\quad D_f(n)\ge (RL-2)Wh.
$$

Start with a minimizing ruler translated to zero. Delete each mark having a later mark less than $2h$ away. Each deletion can be charged to a distinct pair. Summing the global cap over positive distances below $2h$ gives the loss in the hypothesis. Snap the survivors to $\lfloor(x+s)/h\rfloor$ for one common uniform phase $0\le s<h$. The images are at least two apart. Divide them into $J=\lfloor D_f(n)/(Wh)\rfloor+2$ consecutive blocks of width $W$.

The kernel

$$
 K(d,k)=\#\{0\le s<h:\lfloor(d+s)/h\rfloor=k\}
       =\#\{0\le s,t<h:d+s=hk+t\}
$$

counts phases producing coarse distance $k$ from distance $d$, since translating a phase permutes residues. For $k\ge2$ the latter representation gives $h^2$ positive distances with multiplicity and mean $hk$. Concavity yields $\sum_d K(d,k)d^p\le h^2(hk)^p$. Thus the expected number of pairs of coarse distance $k$ is at most $Rk^p$, after division by $h$ for the phase. Distance one is absent. Discarding pairs between blocks can only reduce the count. Expected pattern multiplicities have cost $J$ and mass at least $RM$. Multiplying by $M$ divided by that mass gives feasible weights of cost at most $J/R$. Rearrangement proves the bound.

## Upper bound

Take any feasible $w$ of mass $M$, an integer $G\ge1$ with $G^p\ge M$, and $c'>b$ with $f(d)\ge c'd^p$ for $d\ge h$. Suppose $t>0$, $\delta=tc'-(e^t-1)b>0$ and

$$
 4R C(w)(W+G)h e^{-a}<1,\qquad 4a\le\delta h^p.
$$

Then for every integer $1\le n\le RM-E_W$ there exists an admissible ruler and

$$
 D_f(n)\le R C(w)(W+G)h.
$$

Use $\lfloor Rw_P\rfloor$ copies of each pattern, allocating $G$ empty sites after each block. The resulting set $A$ fits in $N\le RC(w)(W+G)$ sites and has between $RM-E_W$ and $RM$ marks. For $k\le G$ only within-block distances occur. For $k>G$ the number of pairs is at most the number of marks. Both cases give $r_A(k)\le Rk^p$.

Independently replace each site $x$ by $hx+U_x$ with $U_x$ uniform on the integers in $[0,h)$. The lifted set $B$ has no distance below $h$. For fixed positive $d$, the first kernel representation averages two neighboring integers with mean $d/h$. Concavity gives

$$
 \mathbb E r_B(d)=h^{-2}\sum_{k\ge1}r_A(k)K(d,k)
 \le R h^{-1}(d/h)^p=bd^p.
$$

Only coarse edges $(x,x+k)$ with $k=\lfloor d/h\rfloor$ or $k=\lfloor d/h\rfloor+1$ can contribute. Color each by $(k\bmod 2,\lfloor x/k\rfloor\bmod 2)$. Within a color, $k$ is fixed and consecutive edges sharing an endpoint have opposite second bits. Hence each color is a matching. For its count $X$ of realized edges, independence within that matching gives

$$
 \mathbb E\exp(tX-(e^t-1)\mathbb E X-a)\le e^{-a}.
$$

Sum these potentials over four colors and all $0\le d<Nh$. The expected sum is below one, so some assignment makes every exponent negative. Summing over colors for this assignment gives $t r_B(d)<(e^t-1)bd^p+4a\le tc'd^p$ for $h\le d<Nh$. No independence across colors or distances is needed. Take any $n$ marks and translate the first to zero.

## Lean verification

* [Pair counts](../../lean/Diameter/Grid/CellEnergy.lean), [deletions](../../lean/Diameter/Construction/CellThin.lean), [kernel interpolation](../../lean/Diameter/Grid/CellInterpolation.lean), [phase transfer](../../lean/Diameter/Construction/CellTransfer.lean) and [block weights](../../lean/Diameter/Grid/CellProgram.lean) give the compression.
* [Integer rounding](../../lean/Diameter/Construction/CellRound.lean), [mean estimate](../../lean/Diameter/Grid/CellDual.lean), [matching colors](../../lean/Diameter/Construction/CellColor.lean), [simultaneous estimate](../../lean/Diameter/Grid/CellPotential.lean) and [realization](../../lean/Diameter/Construction/CellRealization.lean) give the construction.
* [CellSandwich](../../lean/Diameter/Construction/CellSandwich.lean) proves `compress_bound` and `expand_bound`. [CellSpan](../../lean/Diameter/Construction/CellSpan.lean) proves `span_lower` and `span_upper` for the same minimum as [SublinearMinimum](../../lean/Diameter/SublinearBounds/SublinearMinimum.lean). Apply the latter to the constructed set with at least $n$ marks. The lower statement uses membership of the minimum in the span set, which follows from nonemptiness by well-ordering.

Run `python lean/rebuild.py PATH_TO_MATHLIB CellSpan` with the pinned toolchain.
