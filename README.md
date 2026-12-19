# Counting rulers with distance-dependent multiplicities

**广义 Golomb 标尺的计数与最小直径**　[中文导读](summary-zh.md) · [精确递推与算例](counting-zh.md) · [复现与引用](counting-zh.md#复现与引用)

[Main theorems](#main-theorems) · [Lean verification](lean/README.md) · [BibTeX](CITATION.bib)

AI-generated research draft, 19 December 2026. Not peer reviewed.

本仓库收录 AI 生成的研究草稿、Lean 4 证明与小规模检验。尚未经同行评审。

For a finite set of integer marks, let $R_A(d)$ count pairs at distance $d>0$.
A linear-multiplicity (LM) ruler satisfies $R_A(d)\le d-1$. We study the two
counts in [Gupta and O'Bryant, §7, Problem 5](https://arxiv.org/abs/2605.14229v2)
and the effect of replacing $d-1$ by a general capacity $f(d)$.

## Two counting questions · 两个计数问题

| Question | What is counted | Exact formula | Asymptotic result |
| --- | --- | --- | --- |
| Interval · 区间计数 | All subsets of $[0,n)$, including the empty set and singletons ([A400045](https://oeis.org/A400045)) | [Finite sum](exact-transfer.md#all-interval-rulers) | [Theorem 1](interval-rulers.md#statement) |
| Minimum diameter · 最短标尺 | Exactly $n$ marks, up to translation and reflection | [Recurrence and symmetry correction](exact-transfer.md#minimum-diameter-with-a-fixed-number-of-marks) | [Theorem 3](optimal.md) |

The [exact recurrence](exact-transfer.md) counts finite instances. Its worst-case speedup over enumeration is unknown. Theorems 1 and 3 give two terms in the **logarithm** of each count. Relative error tending to zero for these LM counts remains open in this draft.

第一问的 $n$ 是区间长度，第二问的 $n$ 是刻度数。[中文算例](counting-zh.md)用同一个 $n=4$ 说明为什么两个答案分别是 8 和 2。

## Main theorems

| Part | Paper and scope | Lean entry points |
| --- | --- | --- |
| I · Interval rulers | [Theorems 1–2](interval-rulers.md) on counting, gap counts and window laws | [Count](lean/LinearCount.lean) · [Probability](lean/IntervalProbability.lean) |
| II · Minimum diameter | [Theorems 3–4](optimal.md) on the number and local structure of minimizers | [Count](lean/PointCount.lean) · [Windows](lean/OrientationRule.lean) |
| III · Superlinear capacities | [Theorems 5–6](superlinear.md) on eventual exact diameter and relative enumeration at full layers for $p>1$ | [Point sets](lean/PowerMarks.lean) · [Rejection rate](lean/SharpRejection.lean) |

### Further results

- **Exact counts.** [State and recurrence](exact-transfer.md) · [Interval proof](lean/ShortTotal.lean) · [Reflection classes](lean/ShortOrbit.lean) · [Small checks](check_transfer.py)
- **Local statistics.** [Empirical total variation](window-transition.md) has limits $0,1/e,1$ for one, two and at least three gaps in the LM interval model. See [Poisson pair counts](pair-occupancy.md) and [concentration on an optimal ruler](empirical.md).
- **Diameter for power laws.** For $f(d)\sim cd^p$, $0<p\le1$, a [finite linear program](grid-program.md) approximates the [normalized diameter constant](grid-constant.md) to arbitrary relative precision. See [stability](grid-stability.md) and [the explicit formula near one](sublinear.md).
- **Small exponents.** Follow the [limit at zero](grid-zero.md), [strict upper bound](grid-mixture.md), [first correction](grid-first-order.md), [linear error](grid-linear-error.md) and [lower bound for the remainder](grid-second-order.md). The linear coefficient is still undetermined.
- **Counting methods.** [Single-circuit probability](single-circuit.md) · [Joint path counts](lean/tour-hits.md) · [Inventory transfer](lean/transfer.md) · [Sharp superlinear rejection rate](sharpness.md)

## Verification and citation

[Lean guide](lean/README.md#reproduce-the-checks) · [Main declarations](lean/MainResults.lean) · [Compiler output](lean/main-results.txt)

Run `python -B check_transfer.py` with Python 3.10+ for small exhaustive comparisons.
Other checks cover [Euler tours](verify.py), [tree counts](check_tree.py), [complement counts](check_complements.py) and [scaled weights](check_scaling.py).

The [formal verification guide](lean/README.md) distinguishes individual Lean statements from the surrounding mathematical exposition.

Use the [versioned BibTeX entries](CITATION.bib) for the result you cite. The [archived PDF](rulers.pdf) predates later results and revisions. See the current Markdown papers above for those changes.
