# Exponential concentration of sliding-window tests on minimum-diameter rulers

Research note accompanying [Part II](../counting/optimal.md). AI-generated, not peer reviewed.

## Result

Choose a minimum-diameter linear-multiplicity ruler uniformly up to translation and reflection. For each class choose one of its orientations by any deterministic rule. Write $m$ for the number of gaps and $m=K(K+1)/2+t$ with $0\le t\le K$. Write $W$ for its word of gaps minus two, so its alphabet is $\{0,\ldots,K\}$. Index positions from zero.

Let $1\le r=o(m^{3/40})$, $L=m-r+1$, and let $f$ be any real function bounded in absolute value by one on pairs consisting of a starting position and an $r$-letter word. Define

$$
 F_f(W)=\frac1L\sum_{i=0}^{L-1} f(i,W_{i:i+r}),\qquad
 b_f=\mathbb E f(I,V).
$$

Here $W_{i:i+r}$ includes positions $i$ through $i+r-1$. The comparison start $I$ is uniform on the same $L$ positions and independent of $V$. For the stationary chain with density $2y$ on $(0,1]$ and the next state uniform on $(1-y,1]$, take $V_j=\lceil(K+1)Y_j\rceil-1$. See the [integral construction](../../lean/Guides/rounding.md).

**Theorem.** For every $\varepsilon>0$ there exists $c_\varepsilon>0$ such that, for every such growth schedule $r$, for all sufficiently large $m$, uniformly in the orientation rule and $f$,

$$
 \Pr\{|F_f(W)-b_f|>\varepsilon\}\le 2\exp(-c_\varepsilon m/r).
$$

[Marks.window_probability](../../lean/Probability/Windows/RulerProbability.lean) gives the probability statement. It proves that the sample is nonempty and in bijection with the minimizing point-set classes before bounding the exceptional fraction. It uses the count inequality in [Marks.exponential_windows](../../lean/Probability/Windows/Exponential.lean). The threshold in $m$ can depend on the schedule. Both $f$ and the orientation rule may vary with $m$. The function is fixed before sampling. This does not bound the supremum over tests chosen after seeing the sample.

For example one may count windows belonging to an arbitrary family of patterns, even one depending on the start. For any deterministic list of $J$ tests, the same bound multiplied by $J$ controls the probability of at least one failure. Hence $\log J=o(m/r)$ is allowed. This last observation follows by the union bound.

## Proof

Let $S$ be the sample of words, one per class. [OrientationRule](../../lean/Probability/Windows/OrientationRule.lean) proves the bijection. The [counting estimate](../../lean/Counting/Optimal/EntropyGap.lean) gives

$$
 \log D-\log |S|\le B,\qquad B=40K^{37/20},
$$

where $D$ is the reference denominator. Every attaining word has reference probability at least $1/D$. Fix $z\ge0$ and consider **any** subset $T\subseteq S$ with $|T|>|S|e^{-z}$. Under the uniform law on $T$ the relative entropy against the discrete reference path measure is at most $B+z$. The subset need not cover all reflection classes.

For $s\ge1$ the [finite window inequality](../../lean/Counting/Optimal/Subfamily.lean) now bounds the joint TV distance to $(I,V)$ by

$$
 A(z)=\frac{s}{L}+\sqrt{\frac{(r+s)(B+z)}{2L}}
       +(3/4)^{\lfloor s/2\rfloor}+\frac{6r}{K+1}.
$$

By averaging over the start, the expected test value under this conditional law is exactly the mean of $F_f$ over $T$. Hence it differs from $b_f$ by at most $2A(z)$. If more than an $e^{-z}$ fraction of $S$ had $F_f>b_f+2A(z)$, choose those words for $T$ to obtain a contradiction. Apply the same argument to $-f$ for the lower tail. Thus

$$
 \Pr\{|F_f-b_f|>2A(z)\}\le2e^{-z}.
$$

The argument uses no independence between overlapping windows. [Empirical](../../lean/Probability/Windows/Empirical.lean) verifies the finite averaging identities. [Subfamily](../../lean/Counting/Optimal/Subfamily.lean) verifies the conditioning argument.

Choose a fixed integer $s\ge1$ such that $4(3/4)^{\lfloor s/2\rfloor}<\varepsilon/2$. Set $d=\varepsilon/4$, $c_\varepsilon=d^2/(1+s)$ and $z=c_\varepsilon m/r$. Eventually $2r\le m$, so $2L\ge m$ and $r+s\le(1+s)r$. The extra square-root cost in $A(z)$ is at most $d$. For clarity, the precise bounds used by Lean are

$$
 2A(z)\le 2A(B)+2d\le T+2d,\qquad
 T=4\left(\frac{s}{K^{3/20}}+\sqrt{\frac{80(r+s)}{K^{3/20}}}
 +(3/4)^{\lfloor s/2\rfloor}\right)+\frac{12r}{K+1}.
$$

The first inequality uses $\sqrt{u+v}\le\sqrt u+\sqrt v$ and $B\ge0$. The second is [Marks.enough](../../lean/Probability/Windows/Typical.lean). With $s$ fixed, $T$ tends to $4(3/4)^{\lfloor s/2\rfloor}$. Thus eventually $T<\varepsilon/2$ and $2A(z)\le\varepsilon$.

There is also a shrinking-tolerance version. [Typical](../../lean/Probability/Windows/Typical.lean) takes $s=\lceil C\log m\rceil$, $C>0$, and $z=B$. Its explicit tolerance tends to zero while the exceptional fraction is at most $2e^{-B}$.

## Fixed continuous tests

For fixed $r\ge1$, the normalized comparison gaps $(V_j+2)/\sqrt{2m}$ differ from $Y_j$ uniformly by $O(1/K)$ because $K^2\le2m\le K^2+3K$. Uniform continuity on a compact box now gives convergence of the forecasts for every fixed bounded continuous test. Applying the theorem at half the desired tolerance after rescaling the test gives exponential concentration about the continuous-chain integral. [GapScale](../../lean/Probability/Windows/GapScale.lean) checks a uniform bound of $3/K$ and the passage through a continuous test on the compact box. [ChainForecast](../../lean/Probability/Markov/ChainForecast.lean) transfers the concentration estimate to a continuous comparison law with the given cell probabilities.

[ChainSeed](../../lean/Probability/Markov/ChainSeed.lean) constructs that probability law for each positive window length. The initial state has density $2x$ on $(0,1]$. Each fresh independent uniform seed $U$ sends the state $x$ to $1-x+xU$. [SeedStep](../../lean/Probability/Markov/SeedStep.lean) integrates the seeds in order and rescales each coordinate to the grid. Its theorem **Marks.chain_law** proves that this single law gives the required probabilities on every grid. Theorem **Marks.continuous_test** concludes that for a bounded continuous test on real tuples and fixed positive tolerance the exceptional fraction is at most $2e^{-cm}$ for some $c>0$ and all sufficiently large $m$. The test acts on the actual gaps divided by $\sqrt{2m}$. [RulerInterval.optimal_orthant](../../lean/Probability/Windows/NonnegativeTest.lean) proves the same tail estimate for tests bounded and continuous on $[0,\infty)^r$. Replacing each real input by its positive part gives a continuous extension that preserves every observed value and the integral under the chain law.

[Marks.stationary](../../lean/Probability/Markov/StationaryChain.lean) proves that one transition with an independent uniform seed preserves the initial probability measure. Its proof swaps the integration order on the triangle $a+y>1$ in the unit square. [Marks.continuous_probability](../../lean/Probability/Windows/RulerProbability.lean) gives the exceptional fraction for every globally bounded continuous $f$ on $\mathbb R^r$. For a chosen bound $M>0$ on $|f|$, the proof takes the growing-window constant at tolerance $\varepsilon/(2M)$ and divides it by $r$. The size threshold can also depend on the modulus of continuity of $f$ on $[0,3]^r$. The bound and threshold are uniform over the orientation rule.
