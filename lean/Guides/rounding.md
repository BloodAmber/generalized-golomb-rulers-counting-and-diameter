# The rounded stationary chain and the moving window

[OrientationRule](../Probability/Windows/OrientationRule.lean), theorem **Marks.uniform_ruler_windows**, proves two limits for $m\to\infty$, $r=o(m^{3/40})$, $r\le m$, and $s=\lceil C\log m\rceil$ with any fixed $C>0$. Choose any representative point set from each minimizing reflection class, allowing the rule to depend on the size. [ReverseMinima](../Counting/Optimal/ReverseMinima.lean) checks reflection invariance of the difference counts and injectivity of the word encoding. The theorem proves an eventual bijection from the sampled words to the minimizing point-set classes. Sampling uniformly from these words therefore samples classes uniformly. [WindowScale](../Probability/Windows/WindowScale.lean) also handles arbitrary attaining word families covering all classes.

1. The mean conditional TV distance to the rounded chain tends to zero. The conditioning prefix ends $s$ positions before the start. The bound charges one for each start before $s$.
2. The joint TV distance for the uniform start and its window tends to zero, with an independent uniform start on the comparison side.

The proof combines the [discrete window estimate](attainment.md) with the following direct comparison. It does not require the sequence of rounded states to be Markov.

## Coordinates and normalization

Put $N=K+1$. Scale the continuous state to $x=NY$ in $(0,N]$. Its initial density is $2x/N^2$ and its next state is uniform on $(N-x,N]$. The zero-based letter $i$ corresponds to $B_i=(i,i+1]$, so the paper's letter is $i+1$ and the gap is $i+2$.

[BinDensity](../Probability/Markov/BinDensity.lean) defines a recursion for any prescribed sequence of future bins. Write $D_\varnothing(x)=x$ on this domain and

$$
 D_{iw}(x)=\int_{N-x}^N {\bf1}_{B_i}(y)\frac{D_w(y)}{y}\,dy.
$$

Thus $D_w(x)/x$ is the probability of the specified subsequent bins starting at $x$. [BinMass](../Probability/Markov/BinMass.lean) proves $\sum_w D_w(x)=x$ at each length. The comparison law is defined directly by the iterated integrals

$$
 P(iw)=\frac2{N^2}\int_{B_i}D_w(x)\,dx.
$$

The proof checks measurability, integrability, bin endpoints and normalization. [ChainSeed](../Probability/Markov/ChainSeed.lean) constructs a continuous path of each positive length from an initial state of density $2y$ on $(0,1]$ and independent uniform seeds. [SeedStep](../Probability/Markov/SeedStep.lean) proves equivalence to these finite integrals. Its `future` lemma identifies the subsequent-bin probability by substituting $z=N(1-y+yU)$ in the uniform seed integral. Its `initial_cell` lemma integrates the first state. The resulting measure works for all grid sizes simultaneously.

## A one-sided estimate on whole paths

Write $Q$ for the stationary discrete path law, $d_i=\min(i+3,N)$ for the degree and $Z=\sum_i d_i$. Under $Q$ every allowed directed edge has mass $1/Z$. Pairing $i$ with $N-1-i$ gives $2Z\ge N^2$.

An edge from $i$ to $j$ lies fully inside the continuous support if $i+j\ge N$. At most three allowed successors per row fail this test. [BoundaryMass](../Probability/Markov/BoundaryMass.lean) bounds the $Q$-mass of paths with a failed test by $6(r-1)/N$, using stationarity at each step.

For a full edge, every $x\in B_i$ satisfies $B_j\subseteq(N-x,N]$ and $x\le d_i$. [CellDominance](../Diameter/Grid/CellDominance.lean) uses induction to bound $D_w(x)/x$ below by the discrete run probability along any path of full edges. For $r\ge2$, retain the first full bin integral without dividing by $d_i$. This gives $P(w)\ge Q(w)$ on those paths, since the discrete stationary factor and first transition multiply to $1/Z\le2/N^2$.

Only the remaining paths can contribute to the positive part of $Q-P$. For $r=1$ use $P(i)\ge2i/N^2$ and $Q(i)\le2(i+3)/N^2$. [RoundedTV](../Probability/Markov/RoundedTV.lean) therefore proves

$$
 d_{\rm TV}(Q_r,P_r)\le 6r/N.
$$

[ContinuousWindow](../Probability/Windows/ContinuousWindow.lean) changes the target inside the prefix average. [RoundedWindow](../Probability/Windows/RoundedWindow.lean) takes limits, and [WindowScale](../Probability/Windows/WindowScale.lean) converts both lengths to the paper's scales. This argument gives a direct bound for the same rounded law.
