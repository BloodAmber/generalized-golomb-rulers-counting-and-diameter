# The single-circuit probability of a randomized threshold graph

Separate research note, 19 December 2026. AI-generated work, not peer reviewed. See the [Lean verification guide](../../lean/README.md) for the precise scope.

Consider [Part II, Section 1](optimal.md). Let $K\ge2$, $0\le t\le K$, $s=K(K+1)/2$, $m=s+t$. The base graph on $1,\ldots,K$ has the arcs $i\to j$ with $i+j>K$. For positive $t$ replace the first $t$ arcs $i\to K+1-i$ by $i\to v\to K+1-i$ through a common new vertex $v$. Partition the resulting arcs arbitrarily into complete directed rectangles, including singletons. Pair the outgoing and incoming slots of each rectangle uniformly, then take uniform bijections from incoming to outgoing arcs at the vertices. All these choices are independent. Write $p_{K,t}$ for the probability that the resulting successor permutation is one cycle.

**Proposition.** The probability is independent of the rectangle partition. Uniformly in $t$,

$$
 p_{K,t}=\frac{1+O(\log K/K)}{m}.
$$

For every such partition, [Partition.uniform_error](../../lean/Probability/Circuits/PartitionLaw.lean) gives an explicit bound valid even for small $K$,

$$
 |m p_{K,t}-1|\le\frac{19+6\log K}{K}.
$$

The proof first identifies the probability with that of the Part II experiment via [Partition.probability_eq](../../lean/Probability/Circuits/PartitionLaw.lean). In the latter model Lean derives the [full-layer formula](../../lean/Probability/Circuits/FullLayer.lean), [partial-layer recurrence](../../lean/Probability/Circuits/AllLayers.lean), [endpoint and lower bound](../../lean/Probability/Circuits/LayerMirror.lean) and [peak estimate](../../lean/Probability/Circuits/Peak.lean). Section 4 gives a separate Lean proof of the long-distance estimate for the block experiment.

At $t=0$ the exact value is $1/s$ for odd $K$ and $(1+1/K)/s$ for even $K$. The same formulas hold at $t=1$, with denominator $s$ in both cases.

## 1. Eliminating the randomized rectangles

The following identity works for every finite simple balanced directed graph with positive degrees $b_i$. Put $A$ equal to its adjacency matrix and $D=\operatorname{diag}(b_i)$. Let $\tau$ be any principal cofactor of $D-A$. Then the single-cycle probability is

$$
 p=\frac{\tau}{\prod_i b_i}.
$$

**Proof.** Label each arc by its rectangle. The only condition on labels is closure under crossing. If $(i,j)$ and $(k,l)$ have the same label then $(i,l)$ exists with that label. Interchanging the arcs gives the other corner. [GridAverage](../../lean/Probability/Circuits/GridAverage.lean) identifies each label class with the product of its row and column sets.

Fix a root and an outgoing arc $a$ there. In [GridCircuit](../../lean/Probability/Circuits/GridCircuit.lean), a sample is a pair $(p,r)$ consisting of a label-preserving permutation of the arcs and a bijection from incoming slots to outgoing slots preserving the vertex. The successor is $r\circ p$. It is one cycle precisely when every arc is reached from $a$. There is no restriction on the label of $a$ or on $p(a)$.

For fixed $p$, assign to each arc $e$ the destination of $p(e)$ and keep its source. The graph stays balanced with unchanged degrees. Composition with $p$ identifies routings with successor permutations compatible with this graph, with inverse given by composition with $p^{-1}$. By [BEST](../../lean/Probability/Euler/LastExit.lean) the fraction giving one cycle equals the number of spanning in-trees at the root divided by $\prod_i b_i$. [MatrixTrees](../../lean/Probability/Circuits/MatrixTrees.lean) identifies the numerator with the determinant of the Laplacian with its root row replaced by the root unit row. Expanding at this row gives the principal cofactor, also when the determinant vanishes.

Average the determinant one rectangle at a time. The mean number of arcs in each cell of the rectangle is one. Expand the determinant multilinearly in the centered row contributions from this rectangle. A term using a single centered row has mean zero. In a term using at least two, interchange the two corresponding rows of outgoing slots before pairing. This bijection exchanges the two selected centered rows and leaves all other rows of the term unchanged. The determinant changes sign. The fixed root row is never selected, even when the rectangle meets it. Thus only the constant term survives. [AveragedTree](../../lean/Probability/Circuits/AveragedTree.lean) iterates this identity over the product of the rectangle permutation spaces. The result is the determinant for the original graph. This proves [probability_formula](../../lean/Probability/Circuits/GridCircuit.lean).

[FreeCircuit](../../lean/Probability/Euler/FreeCircuit.lean) checks the degree and balance conditions for the threshold graph. [Partition.independent](../../lean/Probability/Circuits/PartitionLaw.lean) compares any two partitions, even with different finite label sets. The explicit error bound follows from [AllLayers.relative_error](../../lean/Probability/Circuits/CircuitEstimate.lean).

## 2. The unmodified threshold graph

Use $D=\operatorname{diag}(1,\ldots,K)$, $A_{ij}=\mathbf1_{i+j>K}$ and $P=D^{-1}A$. The flag of polynomials of degree at most $j$ evaluated on $1,\ldots,K$ is invariant under $P$. Indeed

$$
 (P x^j)(i)=\frac1i\sum_{a=0}^{i-1}(K-a)^j
$$

is a polynomial of degree $j$ with leading coefficient $(-1)^j/(j+1)$ by the power sum formula. These evaluation vectors for $0\le j<K$ form a basis. Thus all eigenvalues are known, including the simple eigenvalue one.

Write $u=D^{1/2}\mathbf1/\sqrt{s}$ and $H=I-D^{-1/2}AD^{-1/2}+uu^\top$. The symmetric matrix $H$ has eigenvalue one on $u$ and eigenvalues $1-(-1)^j/(j+1)$ for $1\le j<K$ on its orthogonal complement. Hence

$$
 \det H=\prod_{j=1}^{K-1}\left(1-\frac{(-1)^j}{j+1}\right)
 =\begin{cases}1&K\text{ odd},\\1+1/K&K\text{ even}.\end{cases}
$$

Consecutive factors for $j=2a-1,2a$ multiply to one.

To see why $\det H=sp_{K,0}$, the adjugate of $D-A$ is $\tau\mathbf1\mathbf1^\top$ by the zero row and column sums and the simple zero eigenvalue. The rank-one determinant formula for $D-A+(D\mathbf1)(D\mathbf1)^\top/s$ gives $s\tau$. Dividing by $\det D$ proves the claim.

## 3. An exact recurrence for every partial layer

Let $R_t=s p_{K,t}$ and put $\ell=K+1-t$. Then $R_1=R_0$ and for $2\le t\le K$,

$$
 \frac{R_t}{R_{t-1}}=
 \begin{cases}
  1+1/(t\ell),&t<\ell,\\
  1+1/t,&t=\ell,\\
  (1-1/t^2)/(1+1/(t\ell)),&t>\ell.
 \end{cases}
$$

**Proof.** When $t>0$, take the new vertex as the root of the spanning in-tree. Deleting its row and column leaves the $K$ by $K$ matrix

$$
 M_t(i,j)=i\mathbf1_{i=j}-\mathbf1_{i+j>K+1}
    -\mathbf1_{i+j=K+1,\ i>t}.
$$

Write $D_t=\det M_t$. The extra vertex has degree $t$, so $p_{K,t}=D_t/(t K!)$. For $t=1$, the first row of $M_1$ is the first coordinate vector. Expansion there gives precisely the cofactor at vertex 1 of the unmodified graph, and $R_1=R_0$.

Inductively assume $D_{t-1}>0$, and solve $M_{t-1}x=e_t$. Only entry $(t,\ell)$ changes, increasing by one. By linearity in column $\ell$ and Cramer's rule,

$$
 D_t/D_{t-1}=1+x_\ell .
$$

Summing all equations gives $\sum_{j=\ell+1}^K x_j=1$ since those are exactly the deficient columns.

* If $t\le\ell$, sum equations $t,\ldots,\ell$. In the restricted rows each middle column $j$ occurs $j-t+1$ times in the subtracted adjacency matrix, every higher column occurs $\ell-t+1$ times and every lower column is absent. Hence
  $$(t-1)\sum_{j=t}^\ell x_j=\ell-t+2.$$
  Row $\ell$ gives $\ell x_\ell=1+\sum_{j=t}^\ell x_j+\mathbf1_{t=\ell}$. This yields $x_\ell=(\ell+1)/(\ell(t-1))$ for $t<\ell$ and $x_\ell=2/(t-1)$ for $t=\ell$.
* If $t>\ell$, row $\ell$ gives $\ell x_\ell=\sum_{j=t+1}^K x_j$. Now sum rows $\ell+1,\ldots,t$. Middle column $j$ occurs $j-\ell$ times in the subtracted adjacency matrix, each higher column occurs $t-\ell$ times, and column $\ell$ occurs just once in row $t$. Thus
  $$\ell(1-\ell x_\ell)=1+x_\ell+(t-\ell)\ell x_\ell.$$
  This gives $x_\ell=(\ell-1)/(\ell t+1)$.

In both cases $D_t>0$, closing the induction. Multiplying $1+x_\ell$ by $(t-1)/t$ proves the recurrence.

The ratios increase the value up to the midpoint and decrease it thereafter. Pairing $t$ with $K+1-t$ cancels the factors $1+1/(t\ell)$ except for the unpaired last denominator $1+1/K$. Using $\prod_{j=a+1}^K(1-1/j^2)=a(K+1)/((a+1)K)$ with $a=\lceil K/2\rceil$ and including the middle factor when $K$ is odd gives

$$
 R_K=\begin{cases}1& K\text{ odd},\\(K+1)/(K+2)& K\text{ even}.\end{cases}
$$

In particular $p_{K,t}\ge3/(4s)$ for every admissible $K,t$. With $a=\lceil K/2\rceil$, the maximum is attained at $a$ and satisfies $|K\log R_a-\log K|\le4$. In particular it has logarithm $(\log K)/K+O(1/K)$. Indeed $1/(t\ell)=(1/t+1/\ell)/(K+1)$, and the sum from 2 to $\lfloor K/2\rfloor$ is $(\log K+O(1))/(K+1)$ with sum of squares $O(K^{-2})$. The initial and possible central factors contribute $O(1/K)$ to the logarithm. Since $m/s=1+O(1/K)$, the uniform relative error stated above has the correct order.

For the explicit peak estimate, take $b=\lfloor K/2\rfloor$. For $2\le j\le b$ put $u=j(K+1-j)$. We have
$$
 \log\frac{j+2}{j+1}\le\frac1{j+1}\le\frac{K}{u+1}
 \le K\log(1+1/u)\le\frac{K}{u}
 \le\log\frac{j}{j-1}+\frac2K.
$$
Summation gives $\log(b+2)-\log3\le K\log R_b\le\log b+2$ since $0\le K\log R_1\le1$. For odd $K$ the final step to $a$ adds at most $K/a\le2$, proving the bound.

For a direct proof of the uniform error bound, write $R_t=s p_{K,t}$. For $1\le t\le K/2$ the recurrence gives $R_t\le R_0\cdot2t/(t+1)\le3$ by induction, using $\ell\ge t+1$. Hence for $2\le t\le K/2$ the increment is at most $6/(Kt)$, and $1/t\le\log t-\log(t-1)$. Put $c_K=K/(K+2)$ for even $K$ and $c_K=1$ for odd $K$. Pairing the recurrence on opposite sides of the midpoint gives

$$
 R_t=R_{K-t}c_K(1+1/t)\quad (K/2\le t<K),\qquad R_K=R_0 c_K.
$$

The first identity follows by induction from the middle, since each step contributes a paired multiplier $1-1/t^2$. Thus $1-1/K\le R_t\le6$ and $R_t\le1+(7+6\log K)/K$ everywhere. Finally $t/s\le2/K$, which adds at most $12/K$ to the upper bound when replacing $s$ by $m$.

## 4. Consequence for long distances

Use the block experiment of Part II, with its distinguished loop. Write $P_D$ for the probability of a single circuit with some distance $d\ge D$ occurring at least $d$ times in the read word. For $D>K+1$, [AveragedLong](../../lean/Diameter/Linear/AveragedLong.lean) gives

$$
P_D\le \frac{|V|^2}{(M+1)!}
+2\exp\bigl(-D+(e-1)2M|V|(1+\log K)\bigr).
$$

The first term bounds the probability of an arc multiplicity exceeding $M$ by switching and a union bound. On the remaining pairings, [CircuitEvent](../../lean/Probability/Euler/CircuitEvent.lean) injects the violating single circuits into violating exit lists. We count all outgoing orders, including lists that stop early. This gives the second term before conditioning, with no per-pairing success assumption.

[ArbitraryTail](../../lean/Diameter/Linear/ArbitraryTail.lean) takes $M=\lceil\log K\rceil$. Fix any integer $r\ge0$. If $K\ge4$, $\log K\ge\max(30,e^{r+3})$ and $D\ge20K(\log K)^2$, then

$$
P_D\le 6K^{-r}.
$$

Indeed, $n=M+1$ satisfies $n!\ge(n/e)^n\ge e^{(r+2)n}\ge K^{r+2}$ by the exponential series. Since $|V|\le K+1$, the first term is at most $4K^{-r}$. For the second, apply the [drift bound](../../lean/Diameter/Linear/PolynomialLong.lean) with $3M/2$ and $3(D-r\log K)/2$. The substituted parameters obey $3M/2\le2\log K+1$ and $3(D-r\log K)/2\ge20K(\log K)^2$, so the original exponent is at most $-r\log K$. Taking $r=3$ gives $mP_D\le12/K$ since $m\le2K^2$. The theorem `long_negligible` makes this limit uniform in $t$, the block parameters and $D$.

[Exact checks](../../tools/check_tree.py) compare the formula with principal cofactors for all layers through $K=14$, and with direct enumeration of the successor permutations through $K=4$. The checks also enumerate all 61 balanced simple digraphs with positive degrees on three labelled vertices (loops allowed), including all 45 choices of a randomized two-by-two square across these graphs. The threshold tests include a randomized square and two independently randomized squares sharing rows.
