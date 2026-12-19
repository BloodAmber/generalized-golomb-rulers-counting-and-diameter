# Counting rulers with distance-dependent multiplicities

[中文版](README.zh-CN.md) · [Research PDF](pdf/rulers.pdf) · [Main theorems](#main-theorems) · [Lean verification](lean/README.md) · [BibTeX](CITATION.bib)

AI-generated research draft, 20 December 2026. Not peer reviewed.

For a finite set of integer marks, let $R_A(d)$ count pairs at distance $d>0$.
A linear-multiplicity (LM) ruler satisfies $R_A(d)\le d-1$. We study the two
counts in [Gupta and O'Bryant, §7, Problem 5](https://arxiv.org/abs/2605.14229v2)
and the effect of replacing $d-1$ by a general capacity $f(d)$.

## Two counting questions

We treat both readings of the second question. At diameter $L(4)=8$, for example, two reflection classes have four marks and six classes occur across all sizes.

| Question | What is counted | Exact formula | Asymptotic result |
| --- | --- | --- | --- |
| Interval | All subsets of $[0,n)$, including the empty set and singletons ([A400045](https://oeis.org/A400045)) | [Finite sum](paper/counting/exact-transfer.md#all-interval-rulers) | [Theorem 1](paper/counting/interval-rulers.md#statement) |
| Minimum diameter | Exactly $n$ marks, up to translation and reflection | [Recurrence and symmetry correction](paper/counting/exact-transfer.md#minimum-diameter-with-a-fixed-number-of-marks) | [Theorem 3](paper/counting/optimal.md) |
| Diameter $L(n)$ | Any number of marks, up to translation and reflection | [Sum over sizes](paper/counting/relative-transfer.md#fixed-diameter-with-any-number-of-marks) | [Relative error at most $\exp(-K^2/8)$ eventually](lean/Counting/Relative/SpanOrbits.lean) |

The [exact recurrence](paper/counting/exact-transfer.md) counts finite instances. Its worst-case speedup over enumeration is unknown. Theorems 1 and 3 give two terms in the **logarithm** of each count. A [truncated recurrence](paper/counting/relative-transfer.md) approximates the interval and fixed-size counts with relative error at most $\exp(-K^2/4)$ for sufficiently large layer parameter $K$. It keeps distances through $\lceil 2K^2/\log K\rceil$ and uses $\exp(O(K^2))$ states. A simple closed asymptotic formula remains open here. [Lean equivalents](lean/Counting/Relative/Transfer.lean) · [State bound](lean/Counting/Relative/StateBudget.lean)

**Subexponential approximation for $n$-mark minimizers.** A [shorter recurrence](paper/counting/relative-transfer.md#a-subexponential-recurrence-for-a-fixed-number-of-marks) uses $\exp(O(n^{37/40}))$ states with relative error tending to zero. The proof bounds the number of choices that can create a pair at a given distance, conditional on the entire existing suffix. [Lean error and state bounds](lean/Counting/Relative/ShorterOptimal.lean)

**Prior work on diameter.** [Williams](https://doi.org/10.5281/zenodo.24362078) gives the exact LM diameter for every size (Problem 7). [Ivers](https://doi.org/10.5281/zenodo.25140821) also reports a Lean formalization for every size. [Van Doorn and Gupta, Theorem 1](https://arxiv.org/abs/2612.08564) give the leading diameter asymptotic for $p\ge1$. We use our own large-size attainment argument in the enumeration proofs. Part III studies eventual exact equality and enumeration for $p>1$.

## Main theorems

| Part | Paper and scope | Lean entry points |
| --- | --- | --- |
| I · Interval rulers | [Theorems 1–2](paper/counting/interval-rulers.md) on counting, gap counts and window laws | [Count](lean/Counting/Interval/LinearCount.lean) · [Probability](lean/Probability/Windows/IntervalProbability.lean) |
| II · Minimum diameter | [Theorems 3–4](paper/counting/optimal.md) on the number and local structure of minimizers | [Count](lean/Counting/Optimal/PointCount.lean) · [Windows](lean/Probability/Windows/OrientationRule.lean) |
| III · Superlinear capacities | [Theorems 5–6](paper/diameter/superlinear.md) on eventual exact diameter and relative enumeration at full layers for $p>1$ | [Point sets](lean/Diameter/Superlinear/PowerMarks.lean) · [Rejection rate](lean/Diameter/Rejection/SharpRejection.lean) |

### Further results

- **Exact counts.** [State and recurrence](paper/counting/exact-transfer.md) · [Interval proof](lean/Counting/Exact/ShortTotal.lean) · [Reflection classes](lean/Counting/Exact/ShortOrbit.lean) · [Small checks](tools/check_transfer.py)
- **Local statistics.** [Empirical total variation](paper/statistics/window-transition.md) has limits $0,1/e,1$ for one, two and at least three gaps in the LM interval model. See [Poisson pair counts](paper/statistics/pair-occupancy.md) and [concentration on an optimal ruler](paper/statistics/empirical.md).
- **Diameter for power laws.** For $f(d)\sim cd^p$, $0<p\le1$, a [finite linear program](paper/diameter/grid-program.md) approximates the [normalized diameter constant](paper/diameter/grid-constant.md) to arbitrary relative precision. See [stability](paper/diameter/grid-stability.md) and [the explicit formula near one](paper/diameter/sublinear.md).
- **Small exponents.** Follow the [limit at zero](paper/diameter/grid-zero.md), [strict upper bound](paper/diameter/grid-mixture.md), [first correction](paper/diameter/grid-first-order.md), [linear error](paper/diameter/grid-linear-error.md) and [lower bound for the remainder](paper/diameter/grid-second-order.md). The linear coefficient is still undetermined.
- **Counting methods.** [Single-circuit probability](paper/counting/single-circuit.md) · [Joint path counts](lean/Guides/tour-hits.md) · [Inventory transfer](lean/Guides/transfer.md) · [Sharp superlinear rejection rate](paper/diameter/sharpness.md)

## Repository guide

[Paper sources](paper) · [Lean proofs](lean) · [PDF editions](pdf) · [Build and check scripts](tools)

## Verification and citation

[Lean guide](lean/README.md#reproduce-the-checks) · [Main declarations](lean/MainResults.lean)

Run `python -B tools/check_transfer.py` with Python 3.10+ for small exhaustive comparisons.
Other checks cover [Euler tours](tools/check_tours.py), [tree counts](tools/check_tree.py), [complement counts](tools/check_complements.py) and [scaled weights](tools/check_scaling.py).

The [formal verification guide](lean/README.md) distinguishes individual Lean statements from the surrounding mathematical exposition.

Use the [versioned BibTeX entries](CITATION.bib) for the result you cite.

The [English collection](pdf/rulers.pdf) includes all 19 papers and notes. The [Chinese guide](pdf/guide-zh.pdf) covers the main results and worked examples. See [build instructions](tools/README.md) for both editions.
