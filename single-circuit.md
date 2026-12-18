# The single-circuit probability of a randomized threshold graph

Separate research note, 19 December 2026. AI-generated work, not peer reviewed. See the [Lean verification guide](lean/README.md) for the precise scope.

Consider [Part II, Section 1](optimal.md). Let $K\ge2$, $0\le t\le K$, $s=K(K+1)/2$, $m=s+t$. The base graph on $1,\ldots,K$ has the arcs $i\to j$ with $i+j>K$. For positive $t$ replace the first $t$ arcs $i\to K+1-i$ by $i\to v\to K+1-i$ through a common new vertex $v$. Partition the resulting arcs arbitrarily into complete directed rectangles, including singletons. Pair the outgoing and incoming slots of each rectangle uniformly, then take uniform bijections from incoming to outgoing arcs at the vertices. All these choices are independent. Write $p_{K,t}$ for the probability that the resulting successor permutation is one cycle.

**Proposition.** The probability is independent of the rectangle partition. Uniformly in $t$,

$$
 p_{K,t}=\frac{1+O(\log K/K)}{m}.
$$

For the block experiment of Part II, [AllLayers.relative_error](lean/CircuitEstimate.lean) gives an explicit bound valid even for small $K$,

$$
 |m p_{K,t}-1|\le\frac{19+6\log K}{K}.
$$

The finite Lean proof uses the precise partition and distinguished loop in Part II. It derives the [full-layer formula](lean/FullLayer.lean), [partial-layer recurrence](lean/AllLayers.lean), [endpoint and lower bound](lean/LayerMirror.lean) and [peak estimate](lean/Peak.lean) from that model. The general partition argument in Section 1 and the application in Section 4 are stated separately.

At $t=0$ the exact value is $1/s$ for odd $K$ and $(1+1/K)/s$ for even $K$. The same formulas hold at $t=1$, with denominator $s$ in both cases.

## 1. Eliminating the randomized rectangles

The following identity works for every finite simple balanced directed graph with positive degrees $b_i$. Put $A$ equal to its adjacency matrix and $D=\operatorname{diag}(b_i)$. Let $\tau$ be any principal cofactor of $D-A$. Then the single-cycle probability is

$$
 p=\frac{\tau}{\prod_i b_i}.
$$

To see this, form a bipartite directed multigraph by inserting a vertex $c$ for every rectangle $R_c\times C_c$. Connect each $i\in R_c$ to $c$ by $|C_c|$ labelled arcs, and $c$ to each $j\in C_c$ by $|R_c|$ labelled arcs. The new vertex has degree $d_c=|R_c||C_c|$. Its local bijection is exactly the rectangle pairing. Following two successive arcs recovers the original successor permutation on outgoing slots. Every cycle alternates, so the single-cycle events agree.

Let $X,Y$ be the two rectangular adjacency blocks of this graph, $F=\operatorname{diag}(d_c)$. The identity $XF^{-1}Y=A$ holds entrywise. Delete an original root row and column from the expanded Laplacian

$$
 \begin{pmatrix}D&-X\\-Y&F\end{pmatrix}.
$$

Eliminating $F$ gives the corresponding cofactor of $D-A$ times $\prod_c d_c$. By the directed matrix-tree theorem and BEST, the single-cycle probability for independent local bijections is the cofactor divided by the product of all degrees. The extra factors cancel. This also works when the graph has no spanning in-tree, in which case the probability is zero.

Equivalently, one can average the cofactor directly. In a fixed minor expand multilinearly in the rows of one centered random rectangle. Terms using one centered row have zero mean. For terms using at least two, exchanging the two selected centered rows preserves their joint law and negates the determinant. Iteration over the independent rectangles replaces all entries by their original means. Neither argument conditions on a multiplicity cutoff.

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

Only the maximum multiplicity bound in Part II is needed for the exit-list tail estimate. The probability that some multiplicity exceeds $\lceil\log K\rceil$ is $o(1/m)$ by the factorial moment estimate and a union bound. For each remaining graph the probability, with the distinguished loop first at $K$ but **without conditioning on success**, of an exit-list violation at a long distance is superpolynomially small, uniformly in the pairing. The probability under local routings of both a single circuit and the corresponding violation is the probability of a successful violating exit-list walk divided by $K$, by the exact count in Part II. The distinguished loop here is kept fixed as in that construction. Averaging gives $o(1/m)$ without a lower bound for the success probability on any individual graph. Thus the row support and spectral regularity conditions on random graphs can be dropped from this part of the proof.

[Exact checks](check_tree.py) compare the formula with principal cofactors for all layers through $K=14$, and with direct enumeration of the successor permutations through $K=4$. The checks include a randomized square and two independently randomized squares sharing rows.
