# Exact greedy diameters and a relative enumeration theorem above linear growth

Part III. Research draft, 19 December 2026. AI-generated mathematical work, not peer reviewed.

[Theorems 5 and 6 in Lean](../../lean/Diameter/Superlinear/PowerMarks.lean) use a [discrete scaling argument](../../lean/Guides/superlinear.md) and append small partial layers directly. The current proof for overlapping windows avoids a logarithmic loss in the error exponent.

For $f:\mathbb N_{>0}\to\mathbb Z_{\ge0}$ write $D_f(n)$ for the minimum diameter of an $n$-element set of integers having at most $f(d)$ pairs at each distance $d>0$. Assume only

$$
 f(d)\sim c d^p,\qquad c>0,\quad p>1.
$$

The asymptotic diameter was obtained by [van Doorn and Gupta, Theorem 1](https://arxiv.org/abs/2612.08564). We prove eventual exact equality with the greedy lower bound, including incomplete final layers. At full layers we give a relative enumeration and show that the adjacency constraint alone is asymptotically sufficient under uniform sampling among adjacency words of the cheapest inventory. There is no monotonicity hypothesis.

**Theorem 5.** Put $m=n-1$, and write $m=\sum_{i=1}^K f(i)+t$, $0\le t<f(K+1)$. For every sufficiently large $n$,

$$
 D_f(n)=\sum_{i=1}^K i f(i)+(K+1)t.
$$

**Theorem 6.** Suppose $t=0$. List the $m$ cheapest gaps as $w_1\le\cdots\le w_m$, including repetitions, and put $R_j=\#\{k:w_k+w_j\ge K+1\}$. Up to translation (with the two orientations retained when distinct), the number of minimizers is

$$
 \frac{\prod_{j=1}^m(R_j-j+2-\mathbf1_{2w_j\ge K+1})}{\prod_{i=1}^K f(i)!}
 \left(1-\varepsilon_K\right).
$$

Here $0\le\varepsilon_K\le \exp(-c_0 K^p)$ for some constant $c_0>0$ and all sufficiently large $K$. The fraction is the exact count of gap words with this inventory and adjacent sums at least $K+1$. The error bounds the proportion failing any other distance test. The implied positive constants can depend on $f$.

A [separate sharpness argument](sharpness.md) gives a matching lower bound $\exp(-C K^p)$ for the rejected fraction. The [combined Lean theorem](../../lean/Diameter/Rejection/SharpRejection.lean) gives both bounds for the same normalized point-set count.

## 1. The adjacency model

Let $T$ be the threshold and $b_i$ the required number of copies of letter $i\in[1,T-1]$. Label copies distinctly. Call a letter low if $2i<T$ and high otherwise. [Adjacency](../../lean/Foundations/Adjacency.lean) merges the descending low list and ascending high list. When both lists are nonempty the next entry of the order is the low head if the two heads sum to at least $T$, and the high head otherwise. Insert from the end of that order.

Each new letter is compatible with exactly the high letters already present. If the current length is $m'$ and there are $l$ low letters, these low letters block $2l$ different slots, since no two low letters touch. Thus the branching count is $m'+1-2l$. Deleting the last inserted label recovers the predecessor. The product of these counts is the numerator of Theorem 6 by `orderProduct_mkOrder`. Each ordinary word has $\prod_i b_i!$ labellings. [ExactRuler](../../lean/Foundations/ExactRuler.lean) identifies the minimizing lists once a valid word attains the greedy sum.

## 2. Symmetric scaling

Use the intermediate index $j=T-2$. Take $b_i=f(i)$ for $1\le i\le j$ and $b_{j+1}=v$ with $0<v\le f(j+1)$ and $v\ge(j+1)f(1)$. Put $M=\sum b_i$, $S_i=\sum_{k\le i}b_k$ and $G_i=M-S_{i-1}-S_{T-i-1}$. Under $G_i>0$ and $G_i>b_i$ for $i<T-1$, [Scaling](../../lean/Diameter/Scaling/Scaling.lean) constructs nonnegative $a_i$ with $a_i H_i=b_i$ and $H_i=\sum_{k\ge T-i}a_k>0$. Write $A=\sum_i a_i$.

The [uniform profile estimates](../../lean/Guides/superlinear.md#uniform-estimates) verify the conditions and bound $Aa_i$ uniformly, with an additional saving away from the upper endpoint. These estimates use the two-sided power bounds beyond a fixed cutoff and handle the final multiplicity separately.

## 3. Transferring path mass to uniform words

Start a chain with probabilities $b_i/M$ and transitions $\mathbf1_{i+k\ge T}a_k/H_i$. Let $W$ be the set of adjacency words of inventory $b$. For every $E\subseteq W$, the [finite transfer proof](../../lean/Guides/transfer.md) gives

$$
\frac{|E|}{|W|}\le MA^2\prod_{i=1}^{T-1}(G_i+1)\sum_{w\in E}P(w).
$$

It uses the endpoint formula for word probabilities and lower bounds for binomial coefficients at their modes. The logarithm of the loss is $O(j\log j)=o(j^p)$.

## 4. Slack for all other distances

Let $W_0=cj^p$. [DistanceSlack](../../lean/Diameter/Scaling/DistanceSlack.lean) chooses a single $0<e<1$ for all sufficiently large $j$ and all inventories in Section 2. With $V=(1+e)W_0$ it proves

$$
\operatorname{shortCost}(T,b,u)+eW_0\le f(T+u),\qquad
2V+eW_0\le f(d)\quad(d\ge2T).
$$

For $0\le u<T$, the short cost is the stationary expected score for a complete window of three gaps multiplied by $M$. The [pair and triple estimates](../../lean/Guides/superlinear.md#distance-estimates-inside-the-probability-argument) bound their sum using the same tail mass. Above the short range at most two earlier marks can contribute at a step.

The [conditional exponential argument](../../lean/Guides/superlinear.md#concentration-with-exact-inventory) combines opening and closing factors at each step for overlapping windows. The exact inventory enters at the leaves. After allowing one terminal pair and a reserve of $(j+2)f(1)$ occurrences per distance at and above $T$, the total failing path mass is exponentially small in $j^p$. Section 3 transfers this to uniform words. Taking $j=K-1$, $v=f(K)$ proves Theorem 6.

## 5. Incomplete layers

For $t\ge(K+1)f(1)$ and $t>0$, take $j=K$ and $v=t$. Otherwise use a full layer with $j=K-1$. [AppendLayer](../../lean/Diameter/Superlinear/AppendLayer.lean) appends $t$ copies of $K+1$. Each new endpoint introduces at most one occurrence of a given distance, all at distances at least $K+1$. The reserve from Section 4 suffices. [PowerMarks](../../lean/Diameter/Superlinear/PowerMarks.lean) converts the surviving lists to normalized point sets, proving Theorem 5.

The [earlier proof](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/81ed003df724c1b5004f67525b6bc4318d4ba651/superlinear.md) includes the permanent and reinsertion arguments. The present derivation uses the finite transfer inequality and direct appending.
