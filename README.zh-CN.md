# 广义 Golomb 标尺的计数、局部分布与直径

[English](README.md) · [中文导读 PDF](pdf/guide-zh.pdf) · [英文论文集 PDF](pdf/rulers.pdf) · [递推算例](paper/counting/exact-transfer.zh-CN.md) · [复现与引用](paper/counting/exact-transfer.zh-CN.md#复现与引用) · [英文原题](https://arxiv.org/abs/2605.14229v2)

本仓库收录 AI 生成的研究草稿，尚未经同行评审。中文导读包含研究概览和递推算例。完整英文论文集收录计数、局部分布和直径三个主题的现行文稿。

Gupta 和 O’Bryant 在第 7 节问题 5 中问了两个计数问题。所谓线性重数标尺，是一组互不相同的整数刻度，要求每个正整数距离 $d$ 最多出现 $d-1$ 次。例如距离 1 不能出现，距离 2 最多出现一次。下面的对数都取自然底。

| 想了解的问题 | 建议从这里开始 |
| --- | --- |
| 如何算出一个具体整数？ | [四点标尺算例与递推](paper/counting/exact-transfer.zh-CN.md) |
| 规模增大时，数量如何增长？ | [两种计数](#两种计数) · [为什么第二问更难](#为什么第二问更难) |
| 随机标尺上相邻间距有什么规律？ | [最短标尺的间距](#随机选出的最短标尺是什么样) · [窗口频率](#单把标尺上窗口频率的三个极限) |
| 改变每种距离允许出现的次数会怎样？ | [临界扰动](#临界尺度上的精确系数) · [幂律容量和直径常数](#幂律容量和直径常数) |
| 如何核对形式化的结论？ | [核验和范围](#核验和范围) |

## 论文与证明索引

[论文原文](paper) · [Lean 证明](lean) · [PDF 文稿](pdf) · [构建与核对脚本](tools)

| 研究主题 | 英文正文 | 形式化证明 |
| --- | --- | --- |
| 区间计数与局部极限 | [定理 1、2](paper/counting/interval-rulers.md) | [计数](lean/Counting/Interval/LinearCount.lean) · [窗口](lean/Probability/Windows/IntervalProbability.lean) |
| 最短标尺计数与随机间距 | [定理 3、4](paper/counting/optimal.md) | [计数](lean/Counting/Optimal/PointCount.lean) · [窗口](lean/Probability/Windows/OrientationRule.lean) |
| 超线性容量下的最小直径与计数 | [定理 5、6](paper/diameter/superlinear.md) | [点集定理](lean/Diameter/Superlinear/PowerMarks.lean) |
| 精确有限递推 | [有限求和](paper/counting/exact-transfer.md) | [区间](lean/Counting/Exact/ShortTotal.lean) · [最短标尺](lean/Counting/Exact/ShortOrbit.lean) |
| 相对误差趋零的枚举 | [截断递推](paper/counting/relative-transfer.md) | [两种计数](lean/Counting/Relative/Transfer.lean) · [状态数](lean/Counting/Relative/StateBudget.lean) |

## 两种计数

区间计数中，$n$ 表示可放刻度的整数位置数。最短标尺计数中，$n$ 表示必须放置的刻度数。两个问题使用同一套距离限制，样本空间不同。

第 5 题的两问都有精确有限递推。第二问原文只规定直径为 $L(n)$，没有明确限定刻度数。下表把两种读法列开。$L(n)$ 表示恰有 $n$ 个刻度时的最小直径。

| 计数对象 | $n=4$ 时的答案 | Lean 证明 |
| --- | --- | --- |
| $[0,n)$ 内的全部合法子集，含空集，平移后不同的子集分别计数 | 8 | [区间计数](lean/Counting/Exact/ShortTotal.lean) |
| 直径恰为 $L(n)$ 的标尺，刻度数不限，按平移和反射去重 | 6 | [对所有可能的刻度数求和](lean/Counting/Relative/FirstSpanOrbits.lean) |
| 同样的直径和去重规则，另要求恰有 $n$ 个刻度 | 2 | [最短标尺计数](lean/Counting/Exact/ShortOrbit.lean) |

[精确有限求和](paper/counting/exact-transfer.md)能给出每个输入的整数答案。递推表可能很大，目前尚未证明精确算法在最坏情况下比直接枚举更快。

John Akwei 在 [OEIS A400045](https://oeis.org/A400045) 中已给出第一问的递归枚举程序，保留全部已选刻度和距离计数。本仓库的精确递推在给定间隙数 $m$ 后只追踪到距离 $m$。两种算法在 $0\le n\le14$ 的结果一致。

### 规模增大时的对数渐近

第一问统计 $0,\ldots,n-1$ 的所有合格子集，记为 $C(n)$。定理 1 证明

$$
\log C(n)=\frac{(3n)^{2/3}}{2}\left(\frac{\log(3n)}{3}-\frac12\right)+o(n^{2/3}).
$$

原文第二小问写的是直径恰为 $L(n)$。这里先固定 $n$ 个刻度，下文也处理允许任意刻度数的解释。第 7 问单独讨论能否达到直径下界。[Williams](https://doi.org/10.5281/zenodo.24362078) 给出了所有规模的最小直径。[Ivers](https://doi.org/10.5281/zenodo.25140821) 也报告了第 7 问的全规模 Lean 证明。这里统计达到该直径的标尺，平移或镜像视为同一种。设其数目为 $E(n)$，令 $m=n-1$。定理 3 证明

$$
\log E(n)=\frac m2(\log(2m)-1)+O(m^{37/40}).
$$

对数的前两项能说明增长速度。若对数误差为 $R(n)$，换回计数时就会多出因子 $\exp(R(n))$。上面的误差估计还不足以推出这个因子趋于 1。

### 用稀疏容斥精确计数

下面的上界包括记忆化递推和大整数计算。第一行的 $n$ 是区间长度，后两行的 $n$ 决定最小直径 $L(n)$。

| 精确计数对象 | 时间与空间上界 |
| --- | --- |
| 区间内全部标尺 | $\exp(O(n^{4/9}\log n))$ |
| 恰有 $n$ 个刻度的最短标尺 | $\exp(O(\sqrt n\log^2 n))$ |
| 直径为 $L(n)$ 的所有标尺 | $\exp(O(n^{2/3}\log n))$ |

关键是一个确定性限制。取正整数 $K$，设间距个数 $m\le K^2$。先检查短距离，把数轴按宽度 $K$ 分格，记第 $i$ 格内的刻度数为 $c_i$。同格的两个刻度距离小于 $K$，所以只要这些短距离都合格，就有

$$
 \sum_i c_i^2\le m+1+2K^2\le4K^2.
$$

距离落在 $[jK,(j+1)K)$ 的两个刻度，格号只可能相差 $j$ 或 $j+1$。任意平移量 $s$ 都满足 $\sum_i c_i c_{i+s}\le\sum_i c_i^2$。所以这一段最多有 $8K^2$ 对刻度，而每个超限距离至少占用 $jK$ 对。对 $j=1,\ldots,K$ 求和，超限距离个数至多为 $8K(1+\log K)$。

于是，初筛通过后，只要计算到这个阶数的容斥，后续交集就一定为空。每个子问题只保留初筛距离和选定距离的计数器。最短跨度强制库存时，还能利用相邻间距之和至少为 $K+2$ 来缩短窗口。允许任意刻度数时，需另计镜像对称的排列。跨越对称轴的距离也要参与检验。

[英文完整证明](paper/counting/exact-transfer.md#exact-counting-by-sparse-inclusion-exclusion) · [区间计数](lean/Counting/Relative/JointInterval.lean) · [固定刻度数](lean/Counting/Relative/JointExact.lean) · [镜像修正](lean/Counting/Relative/JointMirror.lean) · [状态预算](lean/Counting/Relative/JointAggregate.lean)

### 哪些距离能同时超限

对于一般的距离限制，可以先排除不可能同时超限的组合。例如六个刻度中没有相邻整数时，距离 10 和 11 的起点集互不相交。两种距离分别都可能出现四次以上，却不可能同时各出现至少四次。

[联合超限生成函数](paper/counting/exact-transfer.md#arbitrary-thresholds-and-joint-violations)把这种起点重叠限制与任意有限模板的平移不等式结合起来。每个距离都可以有自己的阈值和变量。把变量全部设为零，就只计算没有超限的对象。所有筛选上界必须对整个候选族成立。这套方法能排除部分交集，尚未降低上表的复杂度指数。[Lean 证明](lean/Counting/Relative/JointDifference.lean)

### 用更短的递推把相对误差压到零

[截断递推](paper/counting/relative-transfer.md)只检查距离 $1$ 到 $H$。记 $T_H(m,S)$ 为这样数到的标尺数，要求起点为零、跨度为 $S$、恰有 $m$ 个间隙，镜像分别计数。对充分大的 $K$，取

$$
H=\left\lceil\frac{2K^2}{\log K}\right\rceil.
$$

- 区间问题取 $K=\lfloor(3n)^{1/3}\rfloor$。用 $1+\sum_{m,S=0}^{n-1}(n-S)T_H(m,S)$ 估计 $C(n)$。加一计入空集，$n-S$ 是起点的选择数。
- 最短标尺问题将 $m=n-1$ 写成 $K(K+1)/2+t$，其中 $0\le t\le K$。取 $S=K(K+1)(K+2)/3+t(K+2)$，用 $T_H(m,S)/2$ 估计 $E(n)$。充分大时，真实最短标尺的每个反射等价类有两个方向。截断后多出来的标尺即使对称，也已计入误差。

两项估计都满足

$$
1\le\frac{\text{估计值}}{\text{真实计数}}\le 1+\exp(-K^2/4).
$$

为什么能忽略远距离？固定一个距离 $d>H$，从左到右决定每个位置是否放刻度。若左边距离 $d$ 的位置已经放了刻度，选中当前位置就会新增一对。证明给两种选择分别赋权，控制它们的权重总和。这样即使许多距离对共用刻度，也能直接控制漏检总数。[权重证明](lean/Counting/Relative/DistanceWeight.lean) · [区间误差](lean/Counting/Relative/IntervalRelative.lean) · [最短标尺误差](lean/Counting/Relative/OptimalRelative.lean)

递推需要记录附近刻度和各距离已使用的次数。这部分合法状态至多有 $\exp(9K^2)$ 种，逐个列出真实标尺的数量则达到 $\exp(\Theta(K^2\log K))$。这是渐近意义上的节省。现有证明需要的规模很大，公式仍需计算递推，尚未得到简洁闭式。

### 固定刻度数时的次指数递推

对恰好有 $n=m+1$ 个刻度的最短标尺，还可以缩短检查距离。令 $R=K^{37/20}$，取 $J=\lceil120R/\log K\rceil$，则对充分大的 $K$ 和全部 $0\le t\le K$，

$$
1\le\frac{T_J(m,S)}{2E(n)}\le 1+\exp(-10R).
$$

这样做放宽了误差上界，换来了更小的递推表。状态数上界从 $\exp(O(n))$ 降到 $\exp(O(n^{37/40}))$。换句话说，任取常数 $\varepsilon>0$，规模充分大后，所需状态数都小于 $\exp(\varepsilon n)$。

关键是每两个相邻间隙之和至少为 $K+2$。从右向左添加间隙时，若想让某个指定距离再出现一次，需要在已有刻度中找到一个配对点。所有候选点都落在长度为 $K$ 的区间内，里面至多容纳两个刻度。即使前面已有的距离对互相重叠，这个限制也始终成立。

还可以把历史压缩成一个间距窗口。设 $T=K+2$，最远检查到距离 $H$，取 $q=\max(1,\lfloor H/T\rfloor)$。从右往左构造排列，只保存已经生成部分最左边的 $2q$ 个间距。任何跨越至少 $2q+2$ 个间距的线段都包含 $q+1$ 对互不重叠的相邻间距，长度至少为 $(q+1)T>H$。因此，每次添加一个间距时，窗口足以计算所有新增命中。

[Lean 证明](lean/Counting/Complements/SignedOptimal.lean)给出该递推与原截断计数在最短跨度上的精确等式，并证明了同一个相对误差极限。窗口缩短了需要保存的历史，各个距离的联合计数器仍然占据主要空间。总体状态数的上界没有降阶。

[英文证明](paper/counting/relative-transfer.md#a-subexponential-recurrence-for-a-fixed-number-of-marks) · [两种选择的上界](lean/Counting/Relative/TwoChoices.lean) · [相对误差和次指数状态数](lean/Counting/Relative/ShorterOptimal.lean)

### 固定直径时允许任意刻度数

例如 $L(4)=8$。只看四个刻度时有两种标尺，允许任意刻度数时共有六种，均已按平移和反射去重。记直径恰为 $S$ 的全部非空标尺类数为 $U(S)$。在上面的贪心跨度处，超过 $m$ 个间隙的标尺一定放不下。将各个刻度数的有向计数和回文修正项分别相加，再除以二，就得到精确计数。

渐近时还可以省掉回文修正项。左右对称的标尺只需给出间隙总数和前一半间隙就能唯一恢复。利用这一点，可以控制少算的对称标尺，也可以独立控制截断多算的标尺。对充分大的 $K$ 和全部 $0\le t\le K$，有

$$
\left|\frac{\sum_{r=0}^m T_H(r,S)}{2U(S)}-1\right|\le \exp(-K^2/8).
$$

[英文证明](paper/counting/relative-transfer.md#fixed-diameter-with-any-number-of-marks) · [点集和反射的 Lean 证明](lean/Counting/Relative/SpanOrbits.lean) · [回文计数上界](lean/Counting/Relative/MirrorHalf.lean)

### 用容斥减少同时记录的距离数

对固定刻度数的最短标尺，可以把上面的状态数上界进一步降到 $\exp(O(\sqrt n\log n))$。这个改进利用了多个距离同时超限时的计数上界。

先检查所有不超过 $64K$ 的距离。对剩下的距离集合 $F=\{64K+1,\ldots,m\}$，令 $A_D$ 表示通过初筛、且在 $D$ 中每个距离都超限的有向排列集合。只算少于 $K$ 个远距离的交集，得到整数

$$
 Z=\sum_{j=0}^{K-1}\ \sum_{D\subseteq F,\ |D|=j}(-1)^j|A_D|.
$$

有超限距离的排列，任选其中一个超限距离，把包含它和不包含它的项配对抵消。截断后剩下的项数至多为该排列超限集合中大小为 $K$ 的子集数。因此只需控制任意指定的 $K$ 个远距离同时超限的排列数。

给距离 $d$ 的每次命中赋权 $K/(K+d)$。一旦该距离超限，它贡献的总权重至少为 $K/2$。另一方面，每步添加一个间距时，新增的命中可能高度相关，但相邻间距之和至少为 $K+2$，把新前缀的端点两两分组就能证明这一步的总权重至多为 $2+4\log(K+K^3)$。再用每个距离至多有两种选择能命中的性质，控制所有选择的指数权重之和。

由此对充分大的 $K$ 及全部 $0\le t\le K$ 得到

$$
 \left|\frac{Z}{2E(n)}-1\right|\le \exp(-10K^{37/20}).
$$

每个子问题只需保存剩余库存、最近的 $2K$ 个间距和至多 $65K$ 个距离计数器。记忆化后，全部子问题合计只需 $\exp(O(K\log K))$ 时间和空间。这里的误差可能有正有负。这个较快的相对近似仍需递推，且只适用于固定刻度数的最短标尺。区间计数和不限刻度数的情形可用上文的稀疏容斥精确计算，时间上界不同。

[完整证明](paper/counting/relative-transfer.md#a-sieve-for-joint-distance-violations) · [联合超限界](lean/Counting/Relative/JointTail.lean) · [相对误差](lean/Counting/Relative/JointLimit.lean) · [整数递推](lean/Counting/Relative/JointTotal.lean) · [状态编码和总数](lean/Counting/Relative/JointState.lean)

### 三种计数的递推规模

区间计数和固定直径但不限刻度数的计数也能缩短检查距离。令 $B=K^2/\log K$，将这两种公式里的 $H$ 换为 $D=\lceil2400B/\log K\rceil$。下表给出缩短后的结果，误差界对充分大的规模成立。第一行的 $n$ 是区间长度，后两行的 $n$ 用于确定最小直径 $L(n)$。

| 计数对象 | 递推表规模上界 | 相对误差上界 |
| --- | --- | --- |
| [区间中所有标尺](lean/Counting/Relative/IntervalTotal.lean) | $\exp(O(n^{2/3}/\log n))$ | $e^{-B}$ |
| [直径为 $L(n)$ 且恰有 $n$ 个刻度](lean/Counting/Relative/JointTotal.lean) | $\exp(O(\sqrt n\log n))$ | $e^{-10K^{37/20}}$ |
| [直径为 $L(n)$ 且允许任意刻度数](lean/Counting/Relative/SpanTotal.lean) | $\exp(O(n/\log n))$ | $e^{-B}$ |

放宽刻度数后，前面的“两种选择”不再有保证。替代办法是在一段长度为 $6K$ 的区间里数候选配对点。间隙很小时，每种间隙的使用次数受到限制。间隙大时，它们要占据更多长度。两项合起来，候选点不超过 $16K^{2/3}$ 个。再对更远的配对点使用指数衰减的权重，就能控制整个递推中多算的数量。[完整证明](paper/counting/relative-transfer.md#a-shorter-recurrence-without-a-prescribed-inventory) · [局部计数](lean/Counting/Relative/TargetBound.lean) · [状态数上界](lean/Counting/Relative/IntervalDepth.lean)

### 区间计数可以边算边决定检查多远

如果只求区间内的标尺总数，还能进一步缩小递推表。仍记 $K=\lfloor(3n)^{1/3}\rfloor$，令 $\ell=\log K$、$B=K^2/\ell$、$W=B/\ell$。上面的固定方案始终检查到约 $2400W$。新方案从 $12K$ 开始逐步增加检查距离 $H$，每次用刚算出的截断总数 $C_H(n)$ 判断能否停止。

具体地，令 $b=\pi^2/12$，并计算

$$
 R_K=\frac{28\ell^2}{K}+\frac3{\ell^2}\left(1+\frac2\ell\right)
 +\frac{\ell}{K}+b+\frac b{1-3/\ell}+\frac{32}{\ell},
$$

$$
 E_K(H)=\frac{K^2}2(\ell-1/2)+(R_K+2/\ell)B-H\ell/6.
$$

把 $\log C_H(n)-E_K(H)-2W$ 估算到绝对误差不超过 $1$，估计值首次达到或超过 $1$ 时停止，记此时的距离为 $J$。对充分大的区间，

$$
 J=o(W),\qquad 1\le \frac{C_J(n)}{C(n)}\le1+e^{-W}.
$$

判断依据是多算的数量至多为 $\exp(E_K(H))$。通过检查时，这个上界已经不超过当前截断总数的 $e^{-2W}$ 倍。整个判断不需要知道真实总数。为了证明检查会提前通过，我们用到了真实总数的第三项系数 $\pi^2/6$ 与 $R_K$ 的极限相等。

所有轮次合计只需 $\exp(o(n^{2/3}/\log n))$ 个表项。代价是误差保证从 $e^{-B}$ 放宽到 $e^{-W}$。这是渐近的表规模上界，证明中的显式条件包括 $\log K\ge12000000$，不能据此推断实际规模上的运行速度。Lean 验证了误差界、停止规则和状态数上界，数值计算对数时的舍入实现另需验证。

[英文证明](paper/counting/relative-transfer.md#adaptive-truncation-for-the-interval-count) · [多算数量的上界](lean/Counting/Relative/FineTotal.lean) · [停止条件](lean/Counting/Relative/FineChoose.lean) · [状态数和误差](lean/Counting/Relative/FineBudget.lean) · [所有轮次的总表项数](lean/Counting/Relative/FineTables.lean)

### 任意整数跨度与镜像对称

现在可以直接指定跨度 $S$，无需先找到一个最小直径恰好等于 $S$ 的刻度数。令 $K=\lfloor(3S)^{1/3}\rfloor-2$，$M=K(K+1)/2+3K$，按这个 $K$ 计算上文的 $B,D$。将间隙数从零到 $M$ 的截断计数相加再除以二，就得到平移和反射视为等价时的计数近似。对每个充分大的整数 $S$，[相对误差至多为 $e^{-B}$](lean/Counting/Relative/SpanUniform.lean)。

为什么可以除以二？记区间计数为 $C(n)$，跨度为 $S$ 的等价类数为 $U(S)$，其中镜像对称的类数为 $P(S)$。对每个正整数 $S$，[精确恒等式](lean/Counting/Relative/SpanDifference.lean)为

$$
2U(S)=C(S+1)-2C(S)+C(S-1)+P(S).
$$

以跨度 $S=12$ 为例，区间计数的二阶差分为 $384-2\times252+167=47$。其中有 5 个标尺镜像对称，其余 42 个两两配对，所以共有 $5+42/2=26$ 个等价类。[直接枚举脚本](tools/check_transfer.py)可复核跨度 1 到 13 的全部结果。

把对称标尺沿中心拆开，左半边每个距离 $d$ 最多出现 $\lfloor(d-1)/2\rfloor$ 次。反过来，给满足这个上限且跨度足够小的左半边留出中心间隔，就能拼出合法的对称标尺。由此得到[镜像计数的对数渐近式](lean/Counting/Relative/MirrorCount.lean)

$$
\log P(S)=\frac{K^2}{4}(\log K-1/2)+o(K^2).
$$

这说明对称标尺在总数中所占比例极小。为了单独估计 $P(S)$，可以从两端向中心逐步添加一对相等的间距，把检查距离扩大到 $8D$。对于充分大的整数跨度，这个[镜像递推](lean/Counting/Relative/MirrorEquivalent.lean)的相对误差至多为 $e^{-292B}$，分母是镜像标尺数 $P(S)$ 本身。即使有刻度对跨过对称轴，[相同状态也能共用递推结果](lean/Counting/Relative/MirrorCache.lean)。[英文推导](paper/counting/relative-transfer.md#arbitrary-integer-spans)

### 一张递推表同时处理多个跨度

现在把区间长度固定为 $n$，用区间参数 $K=\lfloor(3n)^{1/3}\rfloor$、$\ell=\log K$、$B=K^2/\ell$、$W=B/\ell$。向下取整得到 $L=\lfloor K^3/(3\ell^6)\rfloor$。只需对区间总数运行一次自适应递推，在停止距离 $J$ 对应的表中，就能同时读出以下范围内每个整数跨度的近似计数，

$$
 n-\lfloor L/2\rfloor\le S<n.
$$

记 $V(S)$ 为只消除平移的计数，$U(S)$ 为同时消除平移和反射的计数。把最后一张表中跨度为 $S$ 的各个间隙数对应的值相加，得到 $V_J(S)$。对充分大的 $n$，整个范围内都有

$$
 1\le\frac{V_J(S)}{V(S)}\le1+e^{-W/2},\qquad
 \left|\frac{V_J(S)}{2U(S)}-1\right|\le e^{-W/2}.
$$

关键是证明 $V(S)\le C(n)\le e^{W/2}V(S)$。把区间末尾的 $L$ 个位置切下来，这一小段的合法集合数至多为 $e^{W/4}$。剩余部分的每把非空标尺都能在前面补一个足够长的间隙，恰好达到指定跨度。给定原来的起点、间隙数和跨度，就能还原原标尺。这些参数的组合数至多为 $e^{W/4}$。另一方面，跨度为 $S$ 时多算的每把标尺都在起点为零时计入区间总误差，因而可以直接使用总误差上界。

这个比较还给出一个不含递推表的结论。取 $n=S+1$，按上面的区间参数计算 $K$ 和 $B$，则 $X(S)$ 无论取 $V(S)$ 还是 $U(S)$ 都有

$$
 \log X(S)=\frac{K^2}{2}(\log K-1/2)+\left(\frac{\pi^2}{6}+o(1)\right)B.
$$

这是对每个充分大的整数跨度的对数展开。要达到上面的相对精度，仍要使用递推表。

[英文证明](paper/counting/relative-transfer.md#one-adaptive-horizon-for-many-spans) · [区间与跨度的比较](lean/Counting/Relative/FineCompare.lean) · [反射等价类](lean/Counting/Relative/FineOrbits.lean) · [第三项系数](lean/Counting/Relative/FineSpanThird.lean)

### 靠近区间端点时的计数比较

对任意固定的 $\varepsilon>0$，当 $n$ 充分大，上述跨度范围内满足 $n-S\le\varepsilon W/192$ 的所有 $S$ 都有

$$
 V(S)\le C(n)\le V(S)\exp(\varepsilon K/\ell).
$$

特别地，取 $n=S+1$，对数差就缩小到 $o(K/\ell)$。这个上界仍允许两种计数相差很大的倍数。

关键是选择刻度稀疏的位置。令 $a=n-S+J$，把区间从左到右分成长度为 $2a$ 的整块，忽略末尾不足一块的部分。因为总刻度数至多为 $K^2$，至少有一块的刻度数不超过 $12a/K$。删去这一块里的刻度，再把右侧整体左移 $a$。跨过切口的距离都大于 $J$，其余距离不变，所以各个短距离的出现次数都不会增加。

得到的区间长度为 $S-J$。对非空标尺，在左边补一个大于 $J$ 的间隙就能达到跨度 $S$。记录切口、被删刻度和补间隙前的起点、间隙数、跨度，就能还原原集合。使用上面已经证明的 $V_J(S)\le 2V(S)$，总的倍数损失至多为 $(n+1)^{12a/K+5}$。结合 $J+1=o(W)$ 就得到所述上界。

[英文证明](paper/counting/relative-transfer.md#a-sharper-comparison-near-the-endpoint) · [Lean 定理](lean/Counting/Relative/SparseBridge.lean)

### 一张表能覆盖多远

不指定刻度数时，上面两种相对误差界都可以扩大到

$$
 1\le n-S\le K^3/(4\ell^3).
$$

仍只需在长度 $n$ 运行一次自适应递推。证明中另取长度 $S+1$ 对应的截断距离 $H$，只用来比较计数。令 $d=n-S$，删掉长度 $d+2H$ 的稀疏区段内的刻度，将右边左移 $d+H$，留下 $H$ 个空位。这样，跨切口的距离全都大于 $H$。

记录区段的起点后，恢复时只需知道哪些局部位置有刻度。长度 $w$ 的区段若至多有 $m$ 个刻度，可能的记录数至多为 $K^m(1+1/K)^w$。这是因为给每个大小为 $i$ 的子集赋予权重 $K^{-i}$，每条记录的权重至少是 $K^{-m}$。由此，对任意固定的 $0<\delta\le1$，当 $n$ 充分大且 $1\le d\le\delta n/6$ 时，

$$
 0\le\log C(n)-\log V(S)\le(3/2+2\delta)d\ell/K+5\delta K/\ell.
$$

取 $\delta=1/8$，扩大后的范围内右边仍不超过 $W/2$，原来的误差控制就能沿用。这个结论没有消除递推，也没有证明上界中的系数 $3/2$ 最优。

[英文证明](paper/counting/relative-transfer.md#local-encoding-and-a-wider-range-of-spans) · [计数比较](lean/Counting/Relative/BlockSlope.lean) · [两种相对误差](lean/Counting/Relative/BlockRatios.lean)

### 同时指定跨度和刻度数

上一节把所有刻度数的结果相加。现在同时指定跨度 $S$ 和刻度数 $k\ge2$。沿用上一节的区间参数和跨度范围，记 $V_k(S)$ 为只消除平移的计数，$U_k(S)$ 为同时消除平移和反射的计数。令

$$
 z=\pi^2/6,\qquad d_k=\frac{K^2/2-k}{W},\qquad I(d)=(\sqrt d-\sqrt z)^2\quad(d\ge0).
$$

取任意固定的有界闭区间，要求 $d_k$ 落在其中，并且 $S\ge L(k)$。后一个条件可用贪心间隙和判断。对充分大的 $n$，每个满足条件的整数对 $(S,k)$ 都有合法标尺。当区间完全位于正半轴时，跨度条件自动成立。写 $I_0(d)=I(\max(d,0))$。两种计数都[一致满足](lean/Counting/Relative/EdgeCompact.lean)

$$
 \log X_k(S)=\frac{K^2}{2}(\log K-1/2)+\big(z-I_0(d_k)+o(1)\big)B.
$$

**靠近最大刻度数时如何计数？** 令 $r=k-2=j(j+1)/2+t$，其中 $0\le t\le j$。我们构造了一族有 $r$ 个间隙的最短标尺，每个距离 $d\ge j+2$ 都至少还允许多出现一次。给它们在左端添加一个间隙，长度取目标跨度与原跨度之差。只要 $S\ge L(k)$，新间隙就至少为 $j+2$，新增的距离又互不相同。于是对充分大的 $r$ 和所有 $S\ge L(k)$，即使不限制跨度上界，也有[统一下界](lean/Counting/Relative/EdgeLower.lean)

$$
 \log X_{r+2}(S)\ge \frac r2(\log(2r)-1)-120r^{37/40}.
$$

当 $d_k\to0$ 时，这个下界与大偏差上界在 $B$ 的尺度上吻合，得出 $\log X_k(S)=A+o(B)$。从负侧趋近零的可行规模也包括在内。取 $n=S+1$，令 $k_*$ 为区间内最多能放的刻度数。对所有充分大的整数跨度 $S$，这个最大值也能在跨度恰好为 $S$ 时达到。[具有最多刻度的标尺](lean/Counting/Relative/EdgeMaximum.lean)在同跨度标尺中所占比例为 $\exp((-z+o(1))B)$。

这里 $X$ 可以取 $V$ 或 $U$。比如取 $d_k$ 接近 $4z$，则 $I(d_k)$ 接近 $z$，对数计数里的第三项系数接近零。这一规模的标尺在相同跨度的标尺中只占约 $\exp((-z+o(1))B)$ 的比例，其中假设 $d_k\to4z$。

**如何得到相对误差保证？** 给定常数 $v,\varepsilon>0$，只要递推检查到的整数距离满足

$$
 H\ge6\big(v+\varepsilon\big)W,
$$

就能用 $T_H(k-1,S)$ 估计 $V_k(S)$，用它的一半估计 $U_k(S)$，两种相对误差都至多为 $e^{-vB}$。这个充分条件对整个紧集使用同一个检查距离。开始适用的规模可以依赖于紧集、$v$ 和 $\varepsilon$。

**为什么稀有的刻度数也能用同一张表？** 如果直接用所有规模的多计总数来估计某一格的误差，除以该格的真实数量时，估计会放大约 $e^{I_0(d_k)B}$ 倍。现在对每个间隙赋予权重 $e^{(c-1)\log K}$。沿着 $d_k\to d>0$ 的序列取 $c=\sqrt{z/d}$，多计数量的上界和真实计数便都含有 $-I(d_k)B$ 这一项。取比值后它们相消。若偏差趋于零，取充分大的固定权重参数 $c$ 就能将额外代价 $z/c$ 压到任意给定的正数以下。权重只用于[误差证明](lean/Counting/Relative/FineTiltRatio.lean)，实际递推仍然计算整数。

**能不能边算边决定何时停止？** 可以。对每一对指定的跨度和刻度数，逐步增加检查距离 $H$，用已算出的整数 $T_H(k-1,S)$ 和加权上界比较。只要上界能保证多计的数量至多为当前结果的 $e^{-2W}$ 倍，就足以控制相对误差。具体的[停止条件](paper/counting/relative-transfer.md#a-common-adaptive-horizon-for-prescribed-sizes)会额外留出数值计算的余量，无需知道真实答案。

把各对首次通过检查的距离取最大值，记为 $J$。在上述范围内，一张检查到 $J$ 的表就能同时估计所有这些计数。对充分大的 $n$，有

$$
 J=o(W),\qquad
 1\le\frac{T_J(k-1,S)}{V_k(S)}\le1+e^{-W},\qquad
 \left|\frac{T_J(k-1,S)}{2U_k(S)}-1\right|\le e^{-W}.
$$

连同搜索过程中使用过的表，递推条目总数至多为 $\exp(o(B))$。和固定距离的结果相比，这里放宽了误差要求，换来了更小的表规模上界。[Lean 定理](lean/Counting/Relative/FineSharedRatio.lean)允许对数余量的估计误差至多为 1。它没有验证具体的数值计算程序，也没有给出小规模输入的精度保证。

**为什么切去末段还能控制刻度数？** 末段最多有 $q=\lfloor K^2/\ell^4\rfloor$ 个刻度。先从有 $k-1+q$ 个刻度的集合出发，切去末段后继续删除，直到恰好剩 $k-1$ 个刻度。再补一个长间隙，便同时得到所需的跨度和刻度数。记录被删刻度的位置、原起点和跨度只带来 $o(B)$ 的对数损失。

**固定跨度下的抽样。** 从全部有向标尺或全部反射等价类中等概率抽取一个，$d_k$ 满足速度为 $B$、速率函数为 $I$ 的大偏差原理，负半轴上定义 $I=+\infty$。零点的邻域也满足开集下界。固定的负偏差最终不可行。单个刻度数可以有趋于零的负偏差，所以局部公式用连续延拓 $I_0$。

[英文证明](paper/counting/relative-transfer.md#prescribing-both-span-and-number-of-marks) · [联合计数](lean/Counting/Relative/FineJointUniform.lean) · [相对误差](lean/Counting/Relative/FineSizeRatio.lean) · [闭集上界](lean/Counting/Relative/FineSpanClosed.lean) · [开集下界](lean/Counting/Relative/FineSpanOpen.lean)

### 区间计数的定量误差

更一般地，定理 1 允许距离 $d$ 出现至多 $f(d)=cd+O(d^{1-\alpha})$ 次，其中 $c,\alpha>0$。[第一部分正文](paper/counting/interval-rulers.md)给出完整假设和证明。

在定理 1 的双侧容量假设下，令 $K=\lfloor(3n/c)^{1/3}\rfloor$。对充分大的 $n$，[区间计数误差定理](lean/Counting/Interval/IntervalRemainder.lean)把对数计数与 $\frac{cK^2}{2}(\log K-\frac12)$ 的绝对误差控制在 $81cK^2/\log K$ 以内。

### 区间计数的第三项有多大

对于距离 $a$ 至多出现 $a-1$ 次的标尺，令 $K=\lfloor(3n)^{1/3}\rfloor$，$B=K^2/\log K$。[正文第 10 节](paper/counting/interval-rulers.md#10-the-exact-third-coefficient)和 [Lean 极限定理](lean/Counting/LowerBounds/LayerThird.lean)给出

$$
\log C(n)=\frac{K^2}{2}(\log K-1/2)+\left(\frac{\pi^2}{6}+o(1)\right)B.
$$

也就是说，把前两项从对数计数中扣除，再除以 $B$，结果趋于 $\pi^2/6\approx1.644934$。这里统计区间内的所有合法子集。最小直径下固定刻度数的计数需要另外分析。由于 $o(B)$ 仍可能趋于无穷，直接对这个展开式取指数，不能保证相对误差趋零。

证明分两步。首先，双阈值下界和平滑权重上界给出

$$
\frac{B}{250}\le\log C(n)-\frac{K^2}{2}(\log K-1/2)\le\left(\frac{\pi^2}{6}+\frac{36+\pi^2/2}{\log K}\right)B.
$$

第二步用多阈值构造提高下界，使其与上界的极限常数相同。

下界来自把两个阈值分别设在 $K-r$ 和 $K+r$，其中 $r=\lfloor K/(160\log K)\rfloor$。对两个图的边权取平均，能增加下一步间隙的选择，同时抵消跨度代价里关于 $r$ 的一次项。证明先控制每种间隙的访问次数，再处理共享刻度的距离事件。最后按平稳分布对每个起点的路径熵取平均。剔除不合格路径时，若其总概率至多为 $\varepsilon$，对数计数的损失至多为 $1+\varepsilon m\log k$，其中 $m$ 为间隙数，$k=K-r$。这个估计允许不同路径具有不同概率，也避免了重复计算起点不同但刻度集合相同的标尺。[熵计数定理](lean/Counting/LowerBounds/ShannonCount.lean)

上界利用平滑权重，把每一行的和控制在两个错位序列之差以内。求和时中间项抵消，只需估计端点。在阈值两侧保留对数后，可以用同一个函数 $\log(1+e^{-t})$ 来估计误差。把它展开成级数，每一侧都能用平方倒数和的一半来控制。由此，归一化余项的上极限至多为 $\pi^2/6\approx1.644934$。这一平滑权重证明使用了线性重数条件。下面的删点法可以把结果推广到更一般的容量。

[平滑权重证明](paper/counting/interval-rulers.md#8-a-smooth-price-for-all-distances) · [改进后的双边界](lean/Counting/Interval/SoftRemainder.lean) · [正文第 7 节](paper/counting/interval-rulers.md#7-a-positive-third-term-for-interval-counts) · [有限参数证明](lean/Counting/LowerBounds/BlendParameters.lean) · [渐近双边界](lean/Counting/LowerBounds/BlendScale.lean)

### 用多个阈值改进下界的方法

[正文第 9 节](paper/counting/interval-rulers.md#9-a-finite-counting-bound-for-mixtures-of-thresholds)允许把任意有限个阈值按不同权重混合。取正整数 $k$，阈值在 $[k,k+s]$ 内，$1000s\le k$，最高阈值的权重为 $p>0$。间隙取自 $[L,k+s]$，其中 $1\le L\le s+1$。这让我们可以保留双阈值构造中舍去的一部分短间隙。

证明需要处理两个新问题。三个连续间隙的总和可能落在阈值区间内。此时固定中间间隙，按两端较短的那一段分配贡献，就能限制单段、双段和三段的合计。长距离上，下一步的候选间隙可能多达四个。我们按首次超限的距离给坏路径分组，利用更短距离已有的容量限制，控制候选值偏多的次数。整个计算始终使用原来的转移概率。

[有限计数定理](lean/Counting/LowerBounds/LayerFinite.lean)给出了跨度、路径长度和误差的显式条件。例如访问次数估计要求 $\eta pL\ge1$，其中 $\eta$ 是相对偏差参数。因此最高阈值的权重越小，允许的最短间隙也受到更强限制。因此我们先固定阈值层数和各层权重，再令区间长度趋于无穷。

[只用阈值权重的下界](lean/Counting/LowerBounds/LayerVariational.lean)进一步免去了计算整个转移矩阵的步骤。设 $q_x$ 为随机阈值至少为 $x$ 的概率，令 $H(q)=-q\log q-(1-q)\log(1-q)$，零项按连续延拓处理。每个内部间隙都能贡献至少 $\sum_{x=k+1}^{k+s}H(q_x)$ 的额外行熵。另一方面，删去小于 $L$ 的间隙会使边权总和恰好减少 $L(L-1)$。这两项可以直接用来比较不同阈值方案。

在[对称等距阈值](paper/counting/interval-rulers.md#symmetric-thresholds-and-the-midpoint-rule)下，可以精确算出每一层的收益和代价。设中心为 $T$，相邻阈值相距 $R$，右侧第 $i+1$ 层及更远处的总概率为 $u_i$。两侧合计的额外行熵为 $2R\sum_i H(u_i)$，跨度检验中的加权矩比单个中心阈值多出 $(2T+1)R^2\sum_i(2i+1)u_i$。

固定层数和实数步长 $a>0$ 后，令 $u_i=1/(1+e^{a(i+1/2)})$，就能使 $2a\sum_i H(u_i)-a^2\sum_i(2i+1)u_i$ [达到最大值](lean/Counting/LowerBounds/LayerOptimal.lean)。这个最大值为 $2a\sum_{i=0}^{N-1}\log(1+e^{-a(i+1/2)})$，其中 $N$ 是中心每一侧的层数。

如何把它变成标尺计数的下界？令 $\ell=\log K$，$D=\sum_i(2i+1)u_i$。取 $R=\lfloor aK/\ell\rfloor$，再把中心从 $K$ 下移 $\lfloor bK/\ell^2\rfloor$，其中 $b>2a^2D$。这个严格不等式为跨度留出余量。取最短间隙 $L=\lfloor K/\ell^2\rfloor$ 和偏差参数 $\eta=\ell^{-3}$ 后，固定网格的取整和概率损失在除以 $B$ 后都趋于零。让 $b$ 从上方逼近 $2a^2D$，就得到上述最大值作为归一化余项的下极限的一个下界。[整数构造](lean/Counting/LowerBounds/LayerApply.lean) · [固定网格下界](lean/Counting/LowerBounds/LayerLiminf.lean)

最后，给定任意 $t<\pi^2/6$，先选有限个平方倒数，使其和超过 $t$。再选足够小的步长 $a$ 和足够大的有限层数 $N$，使上面的最大值也超过 $t$。此后保持网格不变，才让 $n$ 增大。这个顺序允许所需的区间长度依赖最外层的权重。[有限和逼近证明](lean/Counting/LowerBounds/LayerBasel.lean)

### 改变距离限制后第三项是否保持不变

[定理 1b](paper/counting/interval-rulers.md#11-stability-under-changes-of-capacity)证明，只要 $(f(d)-d)(\log d)^2/d\to0$，上面的第三项系数仍为 $\pi^2/6$。容量可以不单调，有限多个距离的限制也可以任意修改。例如，对所有 $d\ge3$，可以在奇数距离把容量提高到 $\lfloor d+d/(\log d)^3\rfloor$，在偶数距离把容量降低到 $\lfloor d-d/(\log d)^3\rfloor$。误差若达到 $d/(\log d)^2$ 的固定非零倍数，这个定理就不再适用。

证明比较两种容量 $f,g$。给定一把满足 $f$ 的标尺，先删除所有短距离配对的左端点。对于剩下的距离，若某个距离的出现次数仍超过 $g$，就按超出的相对比例给它一个指数权重。把所有权重相加，每次都能找到一个刻度，删除它可让总权重按确定的比例下降。总权重小于 1 后，所有距离都符合 $g$。同一个刻度可能参与多个距离的配对，这些影响都计入了求和。

每删一个点至多需要记录 $n$ 种位置，另留一个符号表示这一步没有删点。结合保留下来的集合就能还原原标尺。交换两种容量的角色，便能证明两个对数计数之差为 $o(K^2/\log K)$。这个误差是在对数尺度上估计的，不能据此断言两种计数之比趋于 1。

[删点估计](lean/Counting/LowerBounds/DeletionStep.lean) · [有限计数比较](lean/Counting/LowerBounds/DeletionCompare.lean) · [Lean 极限定理](lean/Counting/LowerBounds/DeletionThird.lean)

[三段容量界](lean/Counting/LowerBounds/LayerCapacity.lean) · [长距离尾界](lean/Counting/LowerBounds/LayerLongTail.lean) · [首次超限分组](lean/Counting/LowerBounds/LayerFirstFailure.lean)

### 临界尺度上的精确系数

[定理 1d](paper/counting/interval-rulers.md#matching-lower-bound-for-all-real-perturbations)同时覆盖收紧和放宽容量两种情形。沿用前面的 $K,\ell,F,B$，如果

$$
\frac{(f(d)-d)(\log d)^2}{d}\longrightarrow\lambda\in\mathbb R,
$$

那么

$$
\log C_f(n)=F+\left(\frac{\pi^2+\lambda}{6}+o(1)\right)B.
$$

例如，令 $f(d)$ 为 $d+\lambda d/(\log d)^2$ 向下取整后与零的较大值，$d=0,1$ 的限制任意指定。这时相对原模型的容量变化趋于零，对数计数的变化却达到 $(\lambda/6+o(1))B$。当 $\lambda=-\pi^2$ 时第三项消失，再收紧容量就会使这一项变成负数。这个结论说明定理 1b 中的小量条件不能直接放宽为同阶误差。

证明中有两笔变化。改变间距的访问次数会让第三项系数改变 $\lambda/2$。为了让标尺仍放得进原区间，还要重新分配跨度，带来的修正是 $-\lambda/3$。两者合起来得到 $\lambda/6$。实际构造先取比 $\lambda$ 略小的固定数，留出严格余量，最后再逼近目标。

放宽容量时还有一个难点。远距离上的相对增幅可能比中间距离小得多。证明利用间距序列的结构，对每个长距离分别控制整条路径上条件命中概率的总和。即使先前各距离允许的配对数增加到距离值的两倍，扣除只有一个候选间距的情形后，余量仍然足够。按第一次超限的距离分组，就能处理不同配对共用刻度的相关性。

[加权上界](lean/Counting/Interval/CriticalUpper.lean) · [长距离估计](lean/Counting/LowerBounds/LayerLongBudget.lean) · [有限构造](lean/Counting/LowerBounds/CriticalConstruct.lean) · [Lean 极限](lean/Counting/LowerBounds/CriticalLimit.lean)

### 临界扰动如何影响随机标尺

[定理 2d](paper/counting/interval-rulers.md#14-a-local-count-and-a-large-deviation-principle)把随机标尺的刻度数与指定刻度数的计数联系起来。记 $W=K^2/\ell^2$，$z=\pi^2/6$。从满足限制的集合中等概率抽取 $A$，定义

$$
 X_n=\frac{K^2/2-|A|}{W}+\frac{\lambda}{6}.
$$

对任意固定的 $\varepsilon>0$，存在 $v>0$，使得 $\Pr(|X_n-z|\ge\varepsilon)\le 2e^{-vB}$ 最终成立。这意味着容量放宽时，典型刻度数会增加，增加量的主项为 $\lambda W/6$。

如果要求恰好有 $m+1$ 个刻度，且 $(K^2/2-m)/W\to d$，令 $x=d+\lambda/6$。当 $x>0$ 时，这个规模的集合最终一定存在，并且

$$
 \log C_{f,m}(n)=F+(2\sqrt z\sqrt x-d+o(1))B.
$$

把这个计数除以总数，就得到恰好取到这一规模的概率。对概率取对数再除以 $B$，极限为 $-(\sqrt x-\sqrt z)^2$。

更一般地，$X_n$ 满足大偏差原理。速率函数在 $x\ge0$ 时为 $I(x)=(\sqrt x-\sqrt z)^2$，在 $x<0$ 时为正无穷。它描述的是落入一段范围的概率在指数尺度上衰减得多快。闭集给出概率上界，开集给出概率下界。零点的下界通过邻近的正数取得，因此不能据此保证每个趋向零边界的指定整数规模都有解。

[单点计数](lean/Counting/LowerBounds/CriticalFixed.lean) · [单点概率](lean/Counting/LowerBounds/CriticalPoint.lean) · [集中界](lean/Counting/LowerBounds/CriticalTypical.lean) · [大偏差原理](lean/Counting/LowerBounds/CriticalLDP.lean)

### 最多能放多少个刻度

记 $M$ 为区间内满足容量限制的集合最多能有的刻度数。[定理 1e](paper/counting/interval-rulers.md#15-counting-in-terms-of-the-maximum-number-of-marks)证明，在上述临界范围内，

$$
 M=\frac{K^2}{2}+\left(\frac{\lambda}{6}+o(1)\right)W.
$$

上界只用到相邻刻度间距的总和不超过区间长度，以及长度为 $i$ 的相邻间距至多出现 $f(i)$ 次。下界则利用指定刻度数的计数定理，从可行的一侧逼近边界。

把典型刻度数与这个最大值相比，可以看到一个不依赖 $\lambda$ 的规律。无论容量收紧还是放宽，随机标尺通常都比最大值少 $(\pi^2/6+o(1))W$ 个刻度。如果已知 $M$，还可以直接写出对数计数的展开式，

$$
 \log C_f(n)=\frac M2(\log(2M)-1)+
 \left(\frac{\pi^2}{6}+o(1)\right)\frac{4M}{\log(2M)}.
$$

参数 $\lambda$ 已经包含在 $M$ 的变化中。这个关系没有给出精确求 $M$ 的算法，也没有把对数误差缩小到计数本身的相对误差。

[最大刻度数](lean/Counting/LowerBounds/CriticalMaximum.lean) · [与最大值的差距](lean/Counting/LowerBounds/CriticalDistance.lean) · [用最大值表示计数](lean/Counting/LowerBounds/CriticalUniversal.lean)

### 每增加一个刻度，权重乘以多少

给每个合法集合 $A$ 赋予权重 $y^{|A|}$，把所有权重相加得到 $Z_n(y)$。例如 $Z_n(1)$ 就是原来的计数，$Z_n(2)$ 则统计每个刻度可独立选两种颜色的标尺，颜色不影响距离限制。

[定理 1f](paper/counting/interval-rulers.md#16-weighted-enumeration-by-number-of-marks)给出了加权抽样时的平均刻度数。令 $z=\pi^2/6$，取 $y_n=K^{c_n-1}$，其中 $c_n\to c>0$。按权重比例抽取集合，平均刻度数为

$$
 \frac{K^2}{2}+\left(\frac{\lambda}{6}-\frac{z}{c^2}+o(1)\right)W.
$$

与最大值相比，平均少了约 $zW/c^2$ 个刻度。例如把每个刻度的权重从 $1$ 提到 $K$，相当于把 $c$ 从 $1$ 提到 $2$，平均差距缩小到原来的四分之一。任何固定正权重都对应 $c=1$，在这个尺度上看不到平均差距的变化。

对于固定的 $y>0$，加权总数与原计数之比满足

$$
 \log\frac{Z_n(y)}{C_f(n)}
 =(\log y)\left[\frac{K^2}{2}+\left(\frac{\lambda}{6}-z\right)W\right]+o(W).
$$

直接相减两个对数计数公式只能保证误差为 $o(B)$。这里用两种权重下的平均刻度数从两侧夹住对数差，将误差缩小到 $o(W)$。由于 $W$ 本身趋于无穷，这仍不足以推出比值的相对误差趋零。

若只把每个刻度的权重乘以 $e^{h_n}$，且 $h_nW\to t$ 为有限实数，就能得到[相对误差趋零的比值公式](lean/Counting/LowerBounds/CriticalRatio.lean)，

$$
 \frac{Z_n(y_ne^{h_n})}{Z_n(y_n)}
 =(1+o(1))\exp\left\{h_n\frac{K^2}{2}+t\left(\frac{\lambda}{6}-\frac z{c^2}\right)\right\}.
$$

例如取 $y_n=1$、$h_n=1/W$，这个比值就等于 $\exp((\log K)^2/2+\lambda/6-z)(1+o(1))$。这里的相对精度仅适用于小幅改变权重前后的比值，不能单独确定分母 $C_f(n)$。

[生成函数](lean/Counting/LowerBounds/CriticalPressure.lean) · [平均刻度数与权重变化](lean/Counting/LowerBounds/CriticalResponse.lean) · [固定权重](lean/Counting/LowerBounds/CriticalFugacity.lean)

### 一把随机标尺通常有多少个刻度

在区间内所有线性重数标尺中等概率抽取一个集合 $A$。设 $z=\pi^2/6$，$W=K^2/(\log K)^2$，$B=K^2/\log K$。刻度数通常比 $K^2/2$ 少约 $zW$。更准确地说，对每个固定的 $\varepsilon>0$，存在 $v>0$，使充分大的 $n$ 都满足

$$
 \Pr\left(\left|\frac{K^2/2-|A|}{W}-z\right|\ge\varepsilon\right)\le2e^{-vB}.
$$

[正文第 12 节](paper/counting/interval-rulers.md#12-counting-at-a-prescribed-number-of-marks)还给出了指定刻度数的计数。令 $C_m(n)$ 表示恰有 $m+1$ 个刻度的集合数，其中 $m$ 是相邻间隙数。只要整数序列 $m=m(n)$ 满足 $(K^2/2-m)/W\to d>0$，就有

$$
 \log C_m(n)=\frac{K^2}{2}(\log K-1/2)+(2\sqrt z\sqrt d-d+o(1))B.
$$

减去总数的对数，得到恰有 $m+1$ 个刻度的概率为 $\exp(-((\sqrt d-\sqrt z)^2+o(1))B)$。例如缺口系数为 $4z$ 时，概率为 $\exp(-(z+o(1))B)$。缺口系数为 $z$ 时，指数主项为零，单凭这个公式无法判断某个具体整数的概率有多大。

上界给每个间隙附加同一个权重，调整权重就能分别估计刻度偏多或偏少的集合。下界保留指定的间隙数，重新选择对称阈值之间的距离。证明还单独验证了目标集合在充分大时非空。这里没有对相邻的整数刻度数做平均，也没有假设各个间隙独立。

[指定刻度数与单点概率](lean/Counting/Interval/MarkTiltCount.lean) · [非空性](lean/Counting/LowerBounds/LayerLocalPositive.lean) · [指数集中](lean/Counting/Interval/MarkTiltTypical.lean)

**容量变化时，为什么仍能精确指定刻度数？** [定理 2c](paper/counting/interval-rulers.md#transfer-to-nonmonotone-capacities)把指定刻度数的对数计数、单点概率极限和双侧指数集中推广到了所有满足 $(f(d)-d)(\log d)^2/d\to0$ 的容量。

令 $J$ 为从容量 $f$ 转到线性重数限制所需的最坏删点数，$J'$ 为反方向所需的最坏删点数。两者都是 $o(W)$。为了得到恰好 $m+1$ 个刻度，从标准模型中有 $m+J'+1$ 个刻度的标尺出发，先删点满足新限制，再删掉多余刻度，直到恰好剩下 $m+1$ 个。反向比较则从目标集合删到标准模型的 $m-J+1$ 个刻度。这两种偏移都不改变极限中的 $d$，记录删点位置带来的对数代价也是 $o(B)$。

[指定刻度数的推广](lean/Counting/LowerBounds/DeletionLocal.lean) · [双侧集中的推广](lean/Counting/LowerBounds/DeletionConcentration.lean)

### 短距离的容量用了多少

从区间内所有合法标尺中等概率抽一把。距离 $d$ 最多允许出现 $d-1$ 次，实际出现次数 $R_A(d)$ 包括中间隔着其他刻度的点对。令 $K=\lfloor(3n)^{1/3}\rfloor$，$B=K^2/\log K$。前 $K$ 个距离总共有 $K(K-1)/2$ 个可用名额。对充分大的 $n$ 和任意 $u\ge0$，有

$$
 \Pr\left(\sum_{d=1}^K(d-1-R_A(d))\ge 33B+u\right)\le e^{-5B-8u}.
$$

因此，除去比例至多为 $e^{-5B}$ 的例外，未用名额占比小于 $66K/((K-1)\log K)$，随区间增大趋于零。这个估计允许个别距离仍有较多空余，也没有假设不同距离的出现次数相互独立。[正文证明](paper/counting/interval-rulers.md#5-saturation-of-short-distances) · [Lean 定理](lean/Counting/Relative/Saturation.lean)

### 一把随机标尺的完整间隙分布

只统计相邻刻度之间的间隙。令 $m$ 为间隙总数，$\mu_A(D)$ 为长度落在集合 $D$ 中的间隙比例。作为比较，令 $\nu_K$ 在整数 $1\le i\le K$ 上给长度 $i$ 分配概率 $2(i-1)/(K(K-1))$，其余长度的概率为零。

沿用上面的 $K,B$。当区间充分大时，除去比例至多为 $e^{-5B}$ 的标尺，以下两式同时成立。

$$
 |m-K^2/2|\le 513K^2/\log^2 K,\qquad
 \sup_D|\mu_A(D)-\nu_K(D)|\le159/\log K.
$$

例如，拿到标尺后，可以专挑那些出现频率高于参考值的长度组成 $D$。即使这样挑，比例偏差也仍受同一个上界控制。这就是离散分布的总变差距离。常数较保守，适用范围是充分大的区间。

证明的关键是给每个间隙单独计价，从而控制间隙数偏少的概率。再用跨度限制把间隙数的偏差转成整张频数表的误差。这里没有假定各个间隙独立。[英文证明](paper/counting/interval-rulers.md#6-a-quantitative-law-for-the-entire-gap-histogram) · [Lean 定理](lean/Counting/Relative/GapLaw.lean)

### 按刻度数加权的生成多项式

把区间内每把合法标尺 $A$ 的贡献记为 $z^{|A|}$，相加得到 $Z_n(z)$。取 $z=1$ 就是区间总数。取 $z=2$ 时，每多一个刻度，权重就翻倍。空集贡献为 $1$。

令 $K=\lfloor(3n)^{1/3}\rfloor$，$B=K^2/\log K$，$D=\lceil2400B/\log K\rceil$。只保留刻度数与 $K^2/2$ 相差至多 $D$ 的项，同时只检查不超过 $D$ 的距离，得到递推多项式 $P_n$。对充分大的 $n$，写 $z=re^{i\theta}$，限定 $|\theta|\le\pi/(3D)$。

* 当 $r\ge K^{-1/32}$ 时，$Z_n(z)$ 没有零点。这里半径没有上限。
* 当 $K^{-1/32}\le r\le K^{1/32}$ 时，$|P_n(z)/Z_n(z)-1|\le e^{-80B}$。

半径范围随规模扩大，允许的角度则逐渐缩小。复数求和可能发生抵消。证明中将保留项旋转同一个角度，使每一项在实轴上的投影至少为自身模长的一半，再估计删去项和误收项的总量。这给出了多项式取值的相对误差界，不能直接推断每个系数也有相同精度。

[正文与公式](paper/counting/relative-transfer.md#the-generating-polynomial-by-number-of-marks) · [Lean 相对误差](lean/Counting/Relative/ActivityLaw.lean) · [Lean 无零点区域](lean/Counting/Relative/ActivityExterior.lean)

## 为什么第二问更难

一旦要求直径最短，相邻刻度的间距就必须尽可能小。对充分大的 $n$，间距 2 要用一次，3 要用两次，4 要用三次，依此类推，最后一种可能用不满。难点在于排列这些间距。连续几段的和同样是两个刻度之间的距离，也会消耗该距离的次数限额。

把间距减一当作顶点编号，把相邻间距的先后关系当作有向边。沿一条欧拉回路读出顶点，便能精确控制每种间距使用几次。若把每一对顶点之间的边数也固定，得到的排列数会损失约 $\exp(m)$ 倍，足以改变公式的第二项。证明将转移矩阵划成方块，在保持行和、列和的条件下随机分配边数，恢复了这部分排列。

短距离由预先保留的边控制。中等距离通过同时计数许多不共用边的路径控制。长距离按顺序揭示回路，此时每一步最多只有两个已有刻度可能产生指定距离。

### 第一条未饱和的距离约束

有一个可以精确分解的部分。任取一组正整数间距，固定各自的使用次数，从相邻和都至少为 $T$ 的不同排列里均匀抽一个。假设这样的排列存在。对每个 $1\le i\le\lfloor T/2\rfloor$，令 $h=T-i$，分别统计相邻对 $(i,h)$ 与 $(h,i)$ 的出现次数 $P_i,Q_i$。

**不同 $i$ 的向量 $(P_i,Q_i)$ 相互独立。** 同组内两个方向可以相关。例如只有一个 1 和一个 2，取 $T=3$，两个方向恰有一个出现。若 $2i=T$，两个计数完全相同。

把每个间距的副本标上编号，先插入所有不小于 $T$ 的间距，再按 $i$ 从小到大，先插入所有 $h$，再插入所有 $i$。遇到 $h=i$ 只插入一次这一批。把两倍小于 $T$ 的数称为小间距。每次可选的位置恰好是两旁都不挨着小间距的位置，包括符合条件的两端。可选位置总数等于当前长度加一再减去小间距个数的两倍。每次均匀选一个位置，最终能均匀生成所有合法排列，因为插入历史由逆向删除唯一确定，而且每个无标号排列的标号方法一样多。

当 $i<h$ 时，只要记录本组两个方向的计数，再记录相邻对 $(h,h)$ 的个数，就能精确计算下一次插入的各种概率。第三个数处理一个位置同时挨着两个 $h$ 的情况。每组从三个零开始，概率只依赖本组状态和确定的库存。等这组插完，含 $i$ 的互补对再也不会被拆开，由此得到跨组独立性。

**也可以直接提取系数。** 记 $b_a$ 为间距 $a$ 的总重数，$B=b_h$，本组开始前有 $R=1+\sum_{a>h}b_a-\sum_{a<i}b_a$ 个可用位置。插入全部 $h$ 后有 $D=R+B$ 个位置。设原来的位置有 $r$ 个被填入了连续的 $h$，则

$$
 w_r=\Pr(r\text{ 个位置被填入})=
 \frac{\binom Rr\binom{B-1}{r-1}}{\binom{D-1}B}.
$$

这里 $B>0$ 时取 $1\le r\le\min(R,B)$。若 $B=0$，只取 $w_0=1$。这是因为各位置接收的个数在所有总和为 $B$ 的非负整数向量中均匀分布。归纳看，已有 $k$ 个副本时，长度为 $j$ 的一段有 $j+1$ 种插入方式，所以每个目标向量从所有前驱获得的概率都等于前驱的共同概率乘以 $(k+1)/(R+k)$。

若 $i<h$，令 $n=b_i$。从 $D$ 个位置中无放回均匀选出 $n$ 个。未用过的原位置有 $R-r$ 个，每段两端各对应一个方向，段内的 $B-r$ 个位置则同时命中两个方向。所以

$$
 \mathbb E[u^{P_i}v^{Q_i}]=
 \frac{1}{\binom Dn}\sum_r w_r [x^n]
 (1+x)^{R-r}(1+ux)^r(1+vx)^r(1+uvx)^{B-r}.
$$

中心组只计段内相邻对，生成函数为 $\sum_r w_r u^{B-r}$。[Lean 证明](lean/Counting/Complements/RunFormula.lean)把这个公式与逐次插入的概率逐步对应起来。

**两个方向的联合分布还能再化简。** 当 $i<h$ 且 $B,n>0$ 时，令 $L=D-1$，定义未归一化的超几何多项式

$$
 H(a,b,k;z)=[t^k]\, (1+t)^a(1+zt)^b.
$$

对 $0\le k\le L$，记 $S_k(u,v)=H(R,B-1,k;u)H(L-k,k,B;v)$，另记 $S_{L+1}=0$。则有

$$
 \binom Dn\binom LB\mathbb E[u^{P_i}v^{Q_i}]
 = S_n(u,v)+uS_{n-1}(u,v).
$$

每项都是只含 $u$ 和只含 $v$ 的两个多项式相乘，所以联合概率矩阵的秩至多为二。例子 $R=B=n=1$ 给出 $(u+v)/2$，此时秩恰好为二。

证明只需对同一个多项式按两种顺序提取系数。考虑

$$
 (1+ux)\big((1+x)+y(1+vx)\big)^R
 \big((1+ux)+y(1+uvx)\big)^{B-1}.
$$

先取 $y^B$，从两个幂中分别选出 $r$ 和 $B-r$ 个含 $y$ 的项，再取 $x^n$，恰好恢复前面的连续段求和，省去了分母。反过来，两个底数分别是 $(1+y)+x(1+vy)$ 和 $(1+y)+ux(1+vy)$。从两个幂中选出 $k$ 个含 $x$ 的项，得到 $H(R,B-1,k;u)(1+y)^{L-k}(1+vy)^k$。乘上最前面的因子，只有 $k=n,n-1$ 能贡献 $x^n$，再取 $y^B$ 即得[上述等式](lean/Counting/Complements/RunRank.lean)。当 $n=D$ 时所有位置都被选中，只剩第二项，归一化后为 $(uv)^B$。

回到最短标尺，取 $T=K+2$。更短距离的限额已被单个间距用尽。距离 $T$ 的表示只可能来自单个间距或相邻两个间距，因此其出现次数的生成函数可以按组相乘，中心组只计一次。以 $K=32$ 为例，最后一层取 $t=0,16,32$ 时，通过这一项检查的比例分别约为 $96.47\%$、$10.10\%$ 和 $2.40\times10^{-9}$。这些比例只针对这一项检查，仍需控制更大距离。

[独立可读的证明](paper/counting/optimal.md#7-exact-factorization-at-the-first-unsaturated-distance) · [双向独立性](lean/Counting/Complements/StageLaw.lean) · [距离生成函数](lean/Counting/Complements/StageGenerating.lean) · [整数计算](tools/check_stages.py)

### 第一条距离的总次数服从泊松二项分布

固定任意一组正整数间距，从相邻和至少为 $T$ 的不同排列中均匀抽取一个，假设有这样的排列。令 $N_T$ 为所有和等于 $T$ 的连续非空段的数量。存在有限个参数 $0<p_j\le1$，使得

$$
 \mathbb E[z^{N_T}]=\prod_j(1-p_j+p_jz).
$$

也就是说，**总次数与一组独立伯努利变量之和同分布**。每个变量的成功概率可以不同。原排列里相互重叠的片段仍然可能相关。

关键在于上面的秩二公式。当两个变量的虚部都为正时，两个乘积项无法恰好抵消。证明用超几何多项式相邻系数的方向关系，中心组则直接用一个超几何多项式。把两个方向的变量都设为 $z$，再把各组相乘，得到的多项式在上半平面没有零点。其系数为实数，非实根必成共轭对，正实数又不可能是根。因此每个根 $r$ 都是非正实数。把相应因子除以它在一处的值，便得到参数 $p=1/(1-r)$。

**下一条距离就有反例。** 取 $T=5$，间距为 $2,3,3,4$。十二个排列都符合相邻和限制。距离 6 只可能来自两个 3 相邻，或 2 与 4 相邻。把相邻的两项捆成一组可知，两种情形各出现六次，同时出现四次。因此出现零次、一次、两次的排列各有四个，生成函数为 $(1+z+z^2)/3$，有非实根。[Lean 反例](lean/Counting/Complements/StableNext.lean)

[英文证明](paper/counting/optimal.md#real-stability-and-a-poisson-binomial-law) · [实际排列的零点定理](lean/Counting/Complements/StableWord.lean) · [伯努利分解](lean/Counting/Complements/StableBernoulli.lean)

### 第一条未饱和限制会筛掉多少排列

固定 $K\ge2$，每种间距 $1\le d\le K+1$ 用 $d-1$ 次，间距 $T=K+2$ 用 $t$ 次，其中 $0\le t\le K$。在所有相邻和至少为 $T$ 的可行排列中均匀抽样。记 $N_T$ 为距离 $T$ 的总次数。它的均值满足

$$
 K+t-E_K\le\mathbb E[N_T]\le K+t,\qquad E_K=2+8(1+\log K).
$$

距离 $T$ 的容量只有 $K+1$。当 $1\le t\le K$ 时，令 $b=K+1-t$，则

$$
 \Pr(N_T\le K+1)\le
 \exp\big(b\log(K/b)+b-K+(1-b/K)E_K\big).
$$

每个排列里都有 $t$ 个单独的间距贡献距离 $T$，所以伯努利分解中至少有 $t$ 个参数等于一。先去掉这些确定项，再对随机部分使用指数矩估计，就能得到上界。

特别地，$t=K$ 时通过率至多为 $\exp(-K+O(\log K))$。另一个界表明，只要 $t/\sqrt K$ 趋于无穷，通过率就趋于零。这还没有确定 $t$ 与 $\sqrt K$ 同阶时的极限通过率。对于 $K\ge3$ 且贪心跨度可达的情形，把候选排列数乘以上述通过率上界再除以二，就得到按平移和镜像去重的最短标尺数量上界。更大距离还可能继续筛掉排列。

[英文证明](paper/counting/optimal.md#loss-from-the-first-unsaturated-capacity) · [均值公式](lean/Counting/Complements/StableInventory.lean) · [指数界](lean/Counting/Complements/StablePoisson.lean) · [标尺计数上界](lean/Counting/Complements/StableRejection.lean)

### 第一条限制的上下界在指数尺度上匹配

仍在上述非空的候选排列族中均匀抽样。对 $K\ge2$ 和 $1\le t\le K$，记 $b=K+1-t$，$I=b\log(K/b)+b-K$。第一条未饱和距离的通过率 $F_{K,t}$ 满足

$$
 I-12-9\log K\le\log F_{K,t}\le I+10+8\log K.
$$

特别地，$t=K$ 时通过率为 $\exp(-K+O(\log K))$。这里的误差仍允许相差多项式倍数。通过第一条限制的排列可能在后面的距离上超限，因此这个下界不能直接用于全部最短标尺。

令 $Y=N_T-t$，即只数额外命中，记其均值为 $\lambda$。把两方向生成函数的变量同时取零，得到每组零命中概率的二项式系数比。各组相乘给出 $\Pr(Y=0)\ge e^{-K}$。

对于任意独立伯努利变量之和，若其均值为 $\lambda$，则在整数 $1\le j\le\lambda$ 上有 $j\Pr(Y=j)\ge\lambda\Pr(Y=j-1)$。把一个变量去掉后，均值最多降低一，所以可以对所有参数表同时归纳。取 $j=\min(b,\lfloor\lambda\rfloor)$，得到通过率下界 $e^{-K}\lambda^j/j!$。配合均值估计和阶乘界即得上式。零命中概率还给出了方差界 $K-5E_K\le\operatorname{Var}(N_T)\le K$。

[英文证明](paper/counting/optimal.md#matching-exponential-bounds-for-the-first-test) · [零命中下界](lean/Counting/Complements/StableVoid.lean) · [系数不等式](lean/Counting/Complements/StableCoefficients.lean) · [双边界](lean/Counting/Complements/StablePoint.lean) · [伯努利参数界](lean/Counting/Complements/StableVariance.lean)

### 第一条限制的统一相对误差

上面的双边界只确定了指数规模。现在可以给出通过率本身的渐近等价式。在满足相邻和限制的候选集合上均匀抽样，允许 $0\le t\le K$。这个集合总是[非空](lean/Counting/Complements/SteinStock.lean)。对每层 $i$，把 $1\le j\le i$ 整体右移 $\max(0,K+1-i)$，所得各值都能与 $i$ 相邻，且库存量不减。因此相容的间距总数至少等于前 $i$ 层的库存总数，相邻和计数乘积中的每个因子都为正。令 $b=K+1-t$，$a=\min(K,b)$，$z=a/K$，$G(x)=\mathbb E x^Y$。用各组生成函数的乘积计算 $G(z)$，再把各组的对数导数相加，就能算出 $m=zG'(z)/G(z)$。无需展开整个乘积或求根。

$$
 A_{K,t}=\frac{G(z)}{z^b}
 \sum_{k=0}^{b}z^{b-k}e^{-m}\frac{m^k}{k!}.
$$

写 $r=e^{-2}$、$C=1+1/r$、$E_K=10+8\log K$。当 $K\ge2$ 且 $8CE_K\le\sqrt K$ 时，

$$
 A_{K,t}>0,\qquad
 \left|\frac{F_{K,t}}{A_{K,t}}-1\right|
 \le\frac{16C^2E_K}{r\sqrt K}.
$$

关键是先改变抽样权重。即使 $t=K$ 时原通过率已经指数级地小，按 $z^Y/G(z)$ 加权后，新的均值也会靠近截点。各组的零命中概率至少为 $r$，因此在 $|x|<r$ 时，正次项的总绝对值小于常数项，$G(x)$ 没有实根。这迫使每个伯努利参数满足 $1-p_i\ge1/C$。加权后的参数 $q_i=zp_i/(1-p_i+zp_i)$ 满足 $\sum q_i^2\le4C^2z^2E_K$，且 $m\ge a/2$、$(m-a)^2\le m$。

对加权分布应用泊松近似，有限和的绝对误差至多为 $2\sum q_i^2/m$。其中 $k=a$ 一项至少为 $r/\sqrt K$，因此相除后误差仍趋于零。这个估计同时覆盖 $t=0$ 和 $t=K$。后续距离的联合通过率仍需另证。

[完整推导](paper/counting/optimal.md#uniform-relative-error-for-the-first-test) · [有限误差界](lean/Counting/Complements/SteinRelative.lean) · [极限](lean/Counting/Complements/SteinLimit.lean)

### 多个距离之间的有限依赖

继续从相邻和至少为 $T$ 的合法排列中均匀抽样。考虑距离 $T+k$，其中 $k$ 是满足 $0\le 2k<T$ 的整数。连续四个间距的和至少为 $2T$，因此只需统计单个间距、相邻两项与连续三项。

把相邻两项和连续三项的贡献放入一张表 $Y$，列号为 $k$。若相邻两项 $a,b$ 之和等于 $T+k$，就把这一对记入第 $\min(\lfloor T/2\rfloor,a,b)$ 行。若连续三项之和等于 $T+k$，就记入第 $k$ 行。把这一列加起来，再加上库存中等于 $T+k$ 的间距数，就得到该距离的全部出现次数。

**分离定理。** 对任意整数 $1\le c\le\lfloor T/2\rfloor$，下面两部分作为整体相互独立。

- 所有行号 $j<c$ 的格子。
- 每一列 $k$ 中行号 $j\ge c+k$ 的格子。

关键是按插入阶段分开信息。阶段号为 $\min(a,\max(T-a,0))$。第一部分只依赖阶段号小于 $c$ 的字母组成的子词。第二部分只涉及两端都在后续阶段插入的相邻对。记录可选插入位置时，把所有早期字母都记成零，只保留后续字母的具体数值。刚到阶段 $c$ 时，所有可选位置都记为 $(0,0)$，位置总数由库存决定。以后只用更新各类位置和后续字母之间的相邻对数，就能保留第二部分的完整联合分布。

例如同时观察 $T,T+1,T+2$ 且 $T>4$，相隔超过两行的前后两段就相互独立。这个间隔对一般库存不能缩短。对任意 $h\ge1$ 和 $T\ge2h+6$，各取一个 $2,h+2,T-2,2T$，在十二个合法排列上，相隔恰好 $h$ 行的 $Y_{2,0}$ 与 $Y_{h+2,h}$ 的协方差等于 $-1/9$。

这个结论没有假设不同距离的总次数独立。在最短标尺问题中，还要估计所有距离同时满足上限的概率。

[英文证明](paper/counting/optimal.md#8-finite-dependence-for-a-band-of-distances) · [分离定理](lean/Counting/Complements/BandLaw.lean) · [间隔的反例](lean/Counting/Complements/BandSharp.lean)

### 通过第一条限制后，怎样研究其他距离

记 $Y=M_T-b_T$ 为第一列总数。在原来的均匀分布上按 $z^Y/G(z)$ 重新加权，$z>0$，用 $\mathbb E_z$ 表示加权后的期望。每个切口都把第一列恰好分成两部分，因此幂权重也能拆成两侧的乘积。分离定理在这种加权下依然成立。

对行区间 $I=[l,i]$，记 $A_I$ 为保留下来的局部数据。第 $k$ 列仅保留 $l+k\le j\le i$ 的项，若 $l=0$ 则保留所有 $j\le i$ 的项。这里始终要求 $2k<T$。把最右边的区间与其余区间逐次分开可知，互不相交的区间给出的局部数据相互独立。

**精确公式。** 把所有行划分为连续区间，令 $Y_I$ 为区间内第一列之和。给每个区间任取一个实值函数 $f_I$。在原均匀分布下有

$$
 \mathbb E\left[\mathbf 1_{Y\le b}\prod_I f_I(A_I)\right]
 =[x^{\le b}]\prod_I\mathbb E[f_I(A_I)x^{Y_I}].
$$

右边先乘多项式，再把零次至 $b$ 次的系数相加。证明只用到了筛选前的独立性和 $\sum_I Y_I=Y$。若通过率为正，两边再除以通过率即可得到条件期望。例如要研究第二列第 $j$ 行（$j\ge1$），可以把 $[j-1,j]$ 单独分成一块，其余各行各自成块。其他块只需提供已知的第一列生成函数。

**联合上界。** 对贪心库存取上节的 $a,b,z,r$，且 $K$ 充分大。按倾斜分布抽取排列，若 $Y>b$ 就拒绝，否则以概率 $z^{b-Y}$ 接受。每个通过的排列最终获得相同权重。上节证明给出的接受率至少为 $r/(2\sqrt a)$，所以对任意多个不相交区间上的非负函数有

$$
 \mathbb E\left[\prod_I f_I(A_I)\mid Y\le b\right]
 \le\frac{2\sqrt a}{r}\prod_I\mathbb E_z f_I(A_I).
$$

右边的放大因子只出现一次。对长度不超过 $d$、终点不同的重叠窗口，可以按终点除以 $d$ 的余数分组。若每个窗口的统计量 $X_i$ 都满足 $\mathbb E_z e^{X_i}\le1$，先在组内使用乘积上界，再对各组应用指数函数的凸性，即得

$$
 \mathbb E\left[\exp\left(\frac1d\sum_i X_i\right)\mid Y\le b\right]
 \le\frac{2\sqrt a}{r}.
$$

这些结果保留了筛选引入的相关性。对 $k>0$，跨越区间左边界的项没有进入该区间的局部数据，所以精确公式不能直接分解后续整列。上界对常数量级的概率也可能没有信息。

[英文证明](paper/counting/optimal.md#local-statistics-after-the-first-test) · [精确公式](lean/Counting/Complements/BandPolynomial.lean) · [接受率](lean/Counting/Complements/BandAccept.lean) · [联合上界](lean/Counting/Complements/BandTransfer.lean) · [重叠窗口](lean/Counting/Complements/BandColors.lean)

### 保留跨界项的短窗口公式

现在把距离 $T$ 到 $T+d-1$ 的所有项都计入，要求 $2(d-1)<T$。在上节的倾斜分布下，把连续 $d$ 行编成一组，末组可以不足 $d$ 行。对非负权重 $\theta_k$ 记

$$
 C_i=\sum_{\lfloor j/d\rfloor=i}\sum_{k=0}^{d-1}\theta_k Y_{j,k},
 \qquad f_i=e^{-C_i}.
$$

前 $i$ 组只用到 $j<id$ 的行。跳过第 $i$ 组后，余下各组的行号满足 $j\ge id+d\ge id+1+k$。取切口 $c=id+1$，就能应用分离定理。相邻两组仍然可以相关。这样每一项都保留了，包括之前横跨切口的项。

设共 $n$ 组，$Z(i,k)$ 是从第 $i$ 组起连续 $k$ 个因子之积的倾斜期望，$Z(i,0)=1$。整段期望等于联合拉普拉斯变换

$$
 Z(0,n)=\mathbb E_z\exp\left(-\sum_{k=0}^{d-1}
 \theta_k(M_{T+k}-b_{T+k})\right).
$$

**窗口定理。** 只要 $0\le f_i\le1$，隔开一组的前后两段独立，且各组平均损失 $\mathbb E_z(1-f_i)\le\varepsilon\le q(1-q)$，$0<q\le1$，就有下式。取 $a_j=\max(0,j-2m)$，令

$$
 W(n,m)=\prod_{j=0}^{n-1}\frac{Z(a_j,j-a_j+1)}{Z(a_j,j-a_j)}.
$$

则

$$
 \left|\log\frac{Z(0,n)}{W(n,m)}\right|
 \le\frac{n}{q}\left(\frac{2\varepsilon}{q^4}\right)^m.
$$

关键是比较保留全部历史和仅保留最近若干组时，下一个因子对期望的影响。把两个比值交叉相乘再相减，删去中间一个因子后，前后两段分离，差恰好为零。把该因子恢复时，差可以拆成两项，每项都含有一个损失因子。每向前推进两组，差的上界就多乘 $2\varepsilon$。同时每个条件比值都不低于 $q$，控制分母后就得到上式。英文正文给出了逐步证明。

特别地，若每组 $\mathbb E_z C_i\le1/10$，可以取 $q=4/5$、$\varepsilon=1/10$、$m=\lceil4\log(n+1)\rceil$。每次只需连续至多 $2m+1$ 组的期望，对数误差至多 $5/[4(n+1)]$。组数趋于无穷时，变换值与窗口公式之比趋于一。

**适用范围。** 这里逼近的是指数加权的联合变换。要得到所有距离都满足容量上限的概率，还需控制从变换恢复联合计数的误差。窗口本身的计算成本也需另行分析。

[英文证明](paper/counting/optimal.md#a-short-window-for-the-entire-joint-transform) · [两步抵消](lean/Counting/Complements/BandContract.lean) · [窗口定理](lean/Counting/Complements/BandWindow.lean) · [完整距离带](lean/Counting/Complements/BandTransform.lean) · [显式界与极限](lean/Counting/Complements/BandShort.lean)

### 用随机匹配直接估计硬性上限

对实数参数的生成函数有很好的近似，并不自动保证某个整数阈值以下的概率也能得到好的近似。这里直接处理阈值事件。

设 $A$ 是非负整数方阵，阶数为 $N$，且 $A_{xy}\le r_x,c_y$。均匀随机选取一个置换 $\sigma$，得分为 $X=\sum_x A_{x,\sigma(x)}$。记

$$
 \mu=\frac{\sum_{x,y}A_{xy}}N,\qquad
 L=\frac{\sum_{x,y}A_{xy}|A_{xy}-1|+\mu(\sum_x r_x+\sum_y c_y)}N.
$$

对若干独立匹配，把得分、均值和 $L$ 分别相加，仍用相同符号表示。给定非负整数偏移 $s$ 和参考均值 $m\ge1$，对每个整数阈值 $b\ge0$ 都有

$$
 \left|\Pr(s+X\le b)-\Pr(\mathrm{Poisson}(m)\le b)\right|
 \le \frac{2L}m+\frac{7(|m-\mu|+s)}{\sqrt m}.
$$

证明用一次交换强制选中格子 $(x,y)$。只有两行受影响，其中同一列的两项符号相反，差的绝对值至多为该列上界。把这个估计代入泊松方程即可。一个格子同时命中两次时，它在第一项的分子中贡献 $2$，所以没有把共享同一间距的两侧命中当作独立事件。

**与第二个距离的联系。** 对贪心库存，记 $T=K+2$。间距最小为 $2$，任意相邻和至少为 $T$，所以距离 $T+1$ 只能来自相邻对。把不等的相邻对按较小者 $i$ 分组，得到 $X_i$。若 $T$ 为奇数，还要加上两个 $(T+1)/2$ 相邻的次数。令总次数为 $W$。

**筛选后的随机支配。** 对任意正整数间距库存，先在满足相邻和限制的排列中均匀抽样。把和为 $T$ 的相邻对按较小值分组，两个值相等时只计一次。任选一些组，允许不连续，记其命中总数为 $X$，其余组的命中数加上库存中 $T$ 的个数记为 $R$。于是 $M_T=X+R$。只要通过概率为正，对任意非降函数 $f$ 都有

$$
 \mathbb E[f(X)\mid M_T\le b]\le\mathbb E f(X).
$$

证明如下。筛选前各组独立，因此 $X$ 和 $R$ 独立。令 $a=\mathbb E f(X)$，把满足 $R\le b$ 且 $f(b-R)\ge a$ 的情形记作事件 $D$。逐点比较可得

$$
 (f(X)-a)\mathbf1_{X+R\le b}\le(f(X)-a)\mathbf1_D.
$$

通过却不在 $D$ 时，$f(X)\le f(b-R)<a$。未通过却在 $D$ 时，$f(X)\ge f(b-R)\ge a$。其余情形两边相等。由于 $D$ 只依赖 $R$，右边的期望为零。取期望后除以通过概率即得结论。

取 $f(x)=\mathbf1_{x\ge d}$ 可知，每个上尾概率都不会增加。对 $K\ge2$、$0\le t\le K$ 的贪心库存，取单组、$f(x)=x$ 和 $b=K+1$。由筛选前的单组均值公式，筛选后每组均值仍至多为 $2$，即使通过概率指数级地小也成立。此结论没有假定筛选后各组仍然独立，也没有控制第二轮同一槽两侧同时命中的误差。[随机支配证明](lean/Counting/Complements/MatchDominance.lean) · [条件均值界](lean/Counting/Complements/MatchScreenMean.lean)

**整段重排。** 设 $K\ge2$，$0\le t\le K+1$。从满足相邻和限制、且首轮 $M_T\le K+1$ 的不同排列中均匀抽取一个。首轮没有额外命中的概率至少为 $e^{-K}$，此时 $M_T=t$，故可以这样抽样。

固定 $2\le i\le\lfloor T/2\rfloor$。在两端补上虚标记 $T+2$，把区间 $[i,T-i]$ 外的字母都当作锚点。小于 $i$ 的锚点不能紧邻区间内的字母，否则相邻和小于 $T$。因此，只在两个连续锚点都大于 $T-i$ 时设置一个槽。把槽内的连续字母整段取出，空段也保留。由于 $i$ 出现 $i-1$ 次，至少有一个槽。

任意重排这些段。段内相邻对随段移动，槽外固定的相邻对不变，新接缝的和严格大于 $T$，空槽两端直接相邻也满足这一点。因此相邻和限制和首轮计数都不变。再次分段得到相同的锚点和重排后的各段，用逆置换就能恢复原排列，重复段也不影响可逆性。

记 $q=T+1-i$。第 $x$ 个槽的左右锚点是否为 $q$ 用 $a_x,b_x$ 表示，第 $y$ 段的首尾是否为 $i$ 用 $u_y,v_y$ 表示，空段两项均为零。矩阵取 $A_{xy}=a_xu_y+b_xv_y$，行列上界分别为 $a_x+b_x$ 和 $u_y+v_y$。两侧锚点都至少为 $q$，空槽的相邻和至少为 $T+2$。接缝和为 $T+1$ 当且仅当它连接 $q$ 和 $i$，而每个这样的相邻对一定在接缝上。故重排后的匹配得分恰为新的 $X'_i$，总次数变成 $W-X_i+X'_i$。

按槽数分组，每个固定置换在组内都是双射。先对组内排列取平均，再对置换取平均，最后按各组原有概率加权，就得到 $(X_i,W)$ 与 $(X'_i,W-X_i+X'_i)$ 同分布。各切口之间无需独立。记 $S$ 为上述相等对的次数，偶数 $T$ 时置零。取 $m=2\lfloor K/2\rfloor$，逐组应用泊松方程并求和，得到

$$
 |\Pr(W\le K+2)-\Pr(\mathrm{Poisson}(m)\le K+2)|
 \le \sum_i\mathbb E\left[\frac{2L_i}{m}+\frac{7|2-\mu_i|}{\sqrt m}\right]
 +\frac{7\mathbb E S}{\sqrt m}.
$$

**首轮筛选后的双侧重叠。** 记首轮通过后的期望为 $\mathbb E_*$。对 $K\ge2$ 和 $0\le t\le K+1$，把 $L_i$ 的第一项记为 $J_i$，即每个格子贡献 $A_{xy}|A_{xy}-1|/N$。我们有

$$
 \sum_i\mathbb E_*J_i\le4e^2(1+\log K),\qquad
 \mathbb E_*S\le2e^2.
$$

在第 $j$ 阶段结束时，记下两个 $T-j$ 相邻的次数 $Z_j$。在最终排列中删去严格介于 $j$ 与 $T-j$ 之间的字母，恰好恢复这一阶段的排列。把 $Z_j$ 和该阶段两个方向的互补对次数一起保存。筛选前，各阶段保存的三元组相互独立。理由是每阶段这三个计数均从零开始，转移概率只依赖这三个计数和确定的库存、插入步数。给定任意此前历史，该阶段结束时三元组的分布都相同。后续插入可能拆开高值相邻对，所以这里必须使用保存的次数。

设 $Y_j$ 是该阶段对 $M_T$ 的贡献，$R'=M_T-Y_j$，$F$ 是三元组的任意非负函数。筛选前 $R'$ 与整个三元组独立。于是 $\mathbb E[F\mathbf1_{M_T\le b}]\le\mathbb E F\Pr(R'\le b)$。只保留 $Y_j=0$ 的情况就有 $\Pr(M_T\le b)\ge\Pr(Y_j=0)\Pr(R'\le b)$。由单阶段零命中概率至少为 $e^{-2}$，相除得到 $\mathbb E_* F\le e^2\mathbb E F$。

当 $2j<T$ 时，令 $B=K+1-j$、$n=j-1$、$R=1+t+n(B+1)$、$D=R+B$。将 $B$ 个高值分配到 $R$ 个槽，各弱组合等可能。指定槽非空的概率为 $B/(D-1)$，因为从该槽取走一个就得到总数为 $B-1$ 的弱组合。相邻高值对的期望为 $B-RB/(D-1)=B(B-1)/(D-1)$。再从 $D$ 个位置中均匀选取 $n$ 个插入低值，每个相邻对保留的概率是 $(D-n)/D$。由 $D-1\ge jB$ 得

$$
 \mathbb E Z_j=\frac{D-n}{D}\frac{B(B-1)}{D-1}\le K/j,\qquad
 \mathbb E_*Z_j\le e^2K/j.
$$

若 $T$ 为奇数，最后阶段 $j=\lfloor T/2\rfloor$ 满足 $S=Z_j$，且 $K/j\le2$。若 $T$ 为偶数，$S=0$。

在切口 $i=j+1$，两端都带标记的行数恰为 $Z_j$，因为去掉虚标记的锚点序列就是第 $j$ 阶段结束时的排列。两端带标记的列数至多为 $j$，因为每列至少用掉一个 $i$。按之前各阶段高值增加、低值消耗的槽数求和得 $N=1+t+j(K+1-j)\ge jK/2$。只有行列两侧都命中的格子对 $J_i$ 有贡献，每个贡献 $2/N$。所以 $J_{j+1}\le 2Z_jj/N\le4Z_j/K$。取条件期望再对 $j$ 作调和求和即得结论。

乘上比较式中的系数后，重叠项和中心项的贡献都趋于零。下节控制行列拥挤度和匹配均值偏差。[三元组独立性](lean/Counting/Complements/MatchRecord.lean) · [条件期望界](lean/Counting/Complements/MatchGate.lean) · [重叠求和](lean/Counting/Complements/MatchOverlap.lean)

[英文证明](paper/counting/optimal.md#hard-cutoffs-for-slot-matchings) · [匹配界](lean/Counting/Complements/MatchCutoff.lean) · [逐组比较](lean/Counting/Complements/MatchLocal.lean) · [实际计数分解](lean/Counting/Complements/MatchSecond.lean) · [整段重排与第二轮误差界](lean/Counting/Complements/MatchResample.lean) · [穷举核验](tools/check_matches.py)

### 前两轮筛选的相对渐近枚举

设 $K\ge2$，$0\le t\le K$，$T=K+2$。记贪心库存中满足相邻和限制的不同排列数为 $V_{K,t}$，其中同时满足 $M_T\le K+1$ 和 $M_{T+1}\le K+2$ 的排列数为 $D_{K,t}$。使用前文第一条限制的近似式 $A_{K,t}$，一致地有

$$
 D_{K,t}\sim \frac12 V_{K,t}A_{K,t}.
$$

计算 $V_{K,t}$ 时，对 $j=0,\ldots,\lfloor K/2\rfloor$ 取 $R=1+t+j(K+1-j)$、$H=K-j$。每阶段有 $\binom{R+H-1}{H}$ 种方式把相同高值放入各槽。若 $2j<K$，还需乘上 $\binom{R+H}{j}$，对应选取插入低值的位置。反向删除可唯一恢复历史，故各阶段因子相乘就是 $V_{K,t}$。这给出了无需枚举全部排列的两轮公式。通过两轮的排列仍可能违反后续距离限制。

**第二轮条件通过率。** 令 $m=2\lfloor K/2\rfloor$、$L=1+\log K$，首轮通过后再通过第二轮的概率记为 $p_*$。我们证明

$$
 |p_*-\frac{1}{2}|\le\delta_K
 =(4e^2+8)L\frac2m+(14L+2e^2)\frac7{\sqrt m}+\frac{27}{\sqrt m}.
$$

固定切口 $i=j+1$，令 $B=K+1-j$ 为 $q=T-j$ 的重数，$N=jB+1+t$ 为槽数。将左右锚点标记和首尾标记分别求和，记为 $a,b,u,v$。用 $Y_l$ 表示第 $l$ 阶段的首轮命中数。每个 $q$ 都可作左锚点，除非下一个锚点小于 $i$。此时两者直接相邻，后者至多为 $j$，由相邻和限制又至少为 $j$，故行标记的损失恰好来自 $(q,j)$。右锚点情形方向相反。类似地，每个 $i$ 都在某段中。若它不在段首，则前一项至多为 $T-i$，又至少为 $T-i$，所以列标记的损失来自互补对。段尾情形同理。中心阶段同一个相等对可损失两个标记。因此

$$
 0\le a,b\le B,\quad 2B-a-b\le2Y_j,\qquad
 0\le u,v\le j,\quad 2j-u-v\le2Y_i.
$$

匹配均值为 $\mu_i=(au+bv)/N$，拥挤度为 $C_i=(a+b+u+v)/N$。因 $j\le B$ 且 $jB\le N\le jB+3B$，有 $\mu_i\le2$ 和 $C_i\le4/j$。利用 $(B-a)(j-u)$ 与 $(B-b)(j-v)$ 非负，得到

$$
 2N-au-bv\le2(N-jB)+j(2B-a-b)+B(2j-u-v)
 \le B(6+2Y_j+2Y_i).
$$

除以 $N$，用首轮筛选后各组均值至多为 $2$ 的结论，再作调和求和，得到 $\sum_i\mathbb E_*(\mu_i C_i)\le8L$ 和 $\sum_i\mathbb E_*|2-\mu_i|\le14L$。

**泊松分布在阈值两侧的比较。** 设 $m\ge1$，整数 $b$ 满足 $m\le b\le m+3$。令 $P$ 服从均值为 $m$ 的泊松分布，$p_k=\Pr(P=k)$，$h(k)=\mathbf1_{k\le b}$，$\alpha=\mathbb E h(P)$。取前述方程 $mf(y+1)-yf(y)=h(y)-\alpha$ 的解，满足 $f(0)=0$、$|f|\le7/\sqrt m$、一阶差分绝对值至多为 $2/m$。负整数处令 $f=0$。记 $U_k=kp_k f(2b+2-k)$。当 $k\le2b+1$ 时，取 $y=2b+1-k$，利用 $h(y)=1-h(k)$ 和 $(k+1)p_{k+1}=mp_k$，得到

$$
 (1-h(k)-\alpha)p_k+U_{k+1}-U_k
 =p_k[(m-k)(f(y+1)-f(y))+(2m-2b-1)f(y)].
$$

绝对值至多为 $p_k(2|m-k|/m+49/\sqrt m)$。当 $k>2b+1$ 时，两个 $U$ 项都为零，且 $k-m\ge m$，同一上界仍成立。求和时差分项抵消，因为 $U_0=0$ 且 $U_k$ 最终为零。由泊松递推式移项一次、两次分别得 $\mathbb E P=m$ 和 $\mathbb E[P(P-1)]=m^2$。所以方差为 $m$，由 $|x|\le\sqrt m+x^2/\sqrt m$ 得 $\mathbb E|P-m|\le2\sqrt m$。于是 $|1-2\alpha|\le53/\sqrt m$，故 $|\alpha-1/2|\le27/\sqrt m$。

取 $b=K+2$，它与参考均值之差为 $2$ 或 $3$。把上式和四项匹配误差合并即得 $\delta_K$。记 $r=e^{-2}$、$C=1+1/r$、$E_K=10+8\log K$。当 $8CE_K\le\sqrt K$ 时，第一轮定理保证估计分母为正。由 $D_{K,t}=V_{K,t}F_{K,t}p_*$ 及 $0\le p_*\le1$，

$$
 \left|\frac{D_{K,t}}{V_{K,t}A_{K,t}/2}-1\right|
 \le 2\frac{16 C^2 E_K}{r\sqrt K}+2\delta_K.
$$

右侧与 $t$ 无关，且为 $O((1+\log K)/\sqrt K)$。因此即使第一轮通过率指数级地小，前两轮计数的相对误差仍一致趋零。

[均值与拥挤度](lean/Counting/Complements/MatchPoint.lean) · [泊松反射](lean/Counting/Complements/MatchHalf.lean) · [第二轮极限](lean/Counting/Complements/MatchRate.lean) · [两轮计数](lean/Counting/Complements/MatchTwo.lean) · [显式相对误差](lean/Counting/Complements/MatchExplicit.lean) · [数值脚本](tools/check_stages.py) 中的 `two_log_count(K, t)` 返回渐近计数公式的自然对数。

### 保留首轮全部阶段记录的联合逼近

仍取 $K\ge2$、$0\le t\le K$，在首轮通过后的均匀分布 $\Pr_*$ 下令 $W=M_{T+1}$。对每个 $1\le j\le\lfloor T/2\rfloor$，记录 $(j,T-j)$ 和 $(T-j,j)$ 的相邻次数，以及删去严格介于 $j$ 与 $T-j$ 之间的字母后 $(T-j,T-j)$ 的相邻次数。把全部三元组组成向量 $H$。令 $P$ 为独立的均值 $m$ 的泊松变量，$\epsilon_K=\delta_K-27/\sqrt m$，则

$$
 d_{\mathrm{TV}}(\mathcal{L}_*(H,W),\mathcal{L}_*(H,P))\le\epsilon_K.
$$

两边的首个分量分布相同。把总变差定义中的绝对差按记录分组，就得到给定记录后第二轮分布与泊松分布的总变差距离的加权平均，权重是记录出现的概率。个别罕见记录下的误差仍可能很大。

**证明。** 先允许观察排列的任意统计量 $Z$。切口 $i$ 处有 $N$ 个槽，第二轮矩阵记为 $A$，均匀重排各段后的观察值记为 $Z_\sigma$。交换第 $x$ 行与第 $\sigma^{-1}(y)$ 行的像，得到强制匹配格子 $(x,y)$ 的置换 $\sigma^{xy}$。定义

$$
 I(Z)=\sum_i\mathbb E_*\left[\frac1N\sum_{x,y} A_{xy}
 \Pr_\sigma(Z_\sigma\ne Z_{\sigma^{xy}})\right].
$$

任取联合测试函数 $0\le h(z,k)\le1$。对每个 $z$ 分别减去 $\mathbb E h(z,P)$，解前述 Stein 方程，所得 $f_z$ 的上界与差分界均与 $z$ 无关。利用重排双射，连同观察值一起对 $\sigma$ 取平均。记不变的偏移为 $s=W-X_i$，重排后的匹配得分为 $S_\sigma$。每个满足指定匹配的置换恰有 $N$ 个原像，故强制后的置换在该条件下均匀。将得分加权项按格子展开，得到以 $A_{xy}/N$ 为权重的下式的期望之和

$$
 f_{Z_{\sigma^{xy}}}(s+S_{\sigma^{xy}}).
$$

先把下标换回 $Z_\sigma$，由一致上界，每格所付误差至多为 $14/\sqrt m$ 乘观察值变化的概率。再与 $f_{Z_\sigma}(s+S_\sigma+1)$ 比较，两项下标相同，逐点使用差分界 $2/m$ 即可。均值偏差和中心项仍只用一致上界。对切口求和，略去泊松反射一步，就得到[联合估计](lean/Counting/Complements/MatchWatch.lean)

$$
 d_{\mathrm{TV}}(\mathcal{L}_*(Z,W),\mathcal{L}_*(Z,P))
 \le\epsilon_K+14 I(Z)/\sqrt m.
$$

取 $Z=H$。可移动段的接缝两端之和严格大于 $T$，故互补对次数不变。当 $j<i$ 时，投影删去整段。当 $j\ge i$ 时，锚点全部保留，可用槽两端均严格大于 $T-i\ge T-j$，所计的等值对无法跨接缝形成。段内次数随段移动，故[所有记录不变](lean/Counting/Complements/MatchPreserve.lean)，$I(H)=0$，得证。[Lean 中的一致上界与极限](lean/Counting/Complements/MatchHistory.lean)允许测试函数随 $K$ 改变。

**同时观察其他边统计量。** 两端各补一个哨兵 $K+4$。对任意非负整数边费用，路径总费用等于固定项加[矩阵](lean/Counting/Complements/MatchRim.lean) $C$ 的匹配得分。固定项包括固定边和所有段内费用。$C_{xy}$ 是第 $y$ 段放入第 $x$ 槽的两条接缝费用之和，空段只计锚点之间的一条边。设 $r,c$ 分别是行、列最大值，$\mu_i$ 是 $A$ 的匹配均值，令

$$
 B(C)=\frac1N\sum_{x,y} A_{xy}C_{xy}
       +\mu_i\left(\frac1N\sum_x r_x+\frac1N\sum_y c_y\right).
$$

得分改变要求受影响的格子中至少一个为正。除指定格子外，其余格子都在第 $\sigma^{-1}(y)$ 行或第 $\sigma(x)$ 列。两个下标各自均匀，所以把这两个最大值与 $C_{xy}$ 相加再取平均即可控制变化概率。对任意有限组费用取并集界，连同 $H$ 一起观察时有 $I(Z)\le\sum_i\mathbb E_*\sum_C B(C)$，无需费用之间独立。

对 $U=M_{T+2}$，取边和等于 $T+2$ 的指示函数。哨兵边与单个字母都不能命中。若三项命中，由相邻和条件两端只能都是 $2$，而库存只有一个 $2$。四项以上的和至少为 $2T$。因此[边计数恰为第三距离计数](lean/Counting/Complements/MatchThird.lean)。对这项费用记 $B_*=\sum_i\mathbb E_* B(C)$。取两个通过事件的联合指示函数，再用泊松反射，得到[有限估计](lean/Counting/Complements/MatchJoint.lean)

$$
 \left|\Pr_*(W\le K+2,U\le K+3)-\tfrac12\Pr_*(U\le K+3)\right|
 \le\delta_K+14 B_*/\sqrt m.
$$

下面证明 $B_*=O(1+\log K)$，从而右侧一致趋零。

**哪些格子能同时命中？** 记 $q=T+1-i$。令 $D$ 为锚点取值是 $(q,q)$、$(q,q+1)$ 或 $(q+1,q)$ 的槽数，$E$ 为至少一端等于 $i$ 的非空段数。把所有槽中值至多为 $q+1$ 的端点按出现次数计数，记为 $R$。同样统计非空段中值至多为 $i+1$ 的端点，单字母段有两个端点。若 $2i=T$，每个空段再加一，所得总数记为 $S$。则

$$
 B(C)\le DE/N+\mu_i(R+S)/N.
$$

非空段接缝命中第三距离时，锚点至少为 $q$，段端点至少为 $i$，两者和为 $q+i+1$，故各自满足上述上界。空段只有在 $2i=T$ 且两个锚点都是 $q$ 时才可能命中第三距离，且永远不能命中第二距离。同格同时命中须分别发生在两端。按锚点在前的顺序，一端取 $(q,i)$，另一端取 $(q,i+1)$ 或 $(q+1,i)$，此时两项得分均为一。因此乘积仅在上述[矩形](lean/Counting/Complements/MatchRectangle.lean)内可能非零，求和即得结论。

对不同值的锚点对，取 $j=i-1$，只保留至多为 $j$ 或至少为 $T-j$ 的字母。可以在切口 $j$ 重排后统计该投影的相邻对。这个切口的锚点全部保留，先过滤各段再计算段内和接缝费用，消失的段按空段处理。过滤与拼接可交换，因此仍能精确分成固定项与匹配得分，见[投影边恒等式](lean/Counting/Complements/MatchProjected.lean)。

### 第二与第三距离的渐近解耦

仍在首轮通过后的均匀分布下，对 $K\ge2$ 和全部 $0\le t\le K$，有

$$
 B_*\le(4e^2+304)(1+\log K)+2.
$$

因此，令 $P$ 为与 $(H,U)$ 独立的均值 $m$ 的泊松变量，有

$$
 d_{\mathrm{TV}}(\mathcal L_*(H,U,W),\mathcal L_*(H,U,P))
 \le\epsilon_K+14 B_*/\sqrt m=O((1+\log K)/\sqrt K).
$$

这意味着，即使同时观察首轮全部阶段记录和第三距离的**精确计数**，仍可以在联合测试中把第二距离计数替换为独立泊松变量。对任意取值在 $[0,1]$ 的测试，期望之差均受上式控制。这里保留了 $(H,U)$ 本身的联合分布。

**证明。** 令 $j=i-1$，$q=T-j$，记切口 $i$ 的槽数为 $N_i$。先给出[行](lean/Counting/Complements/MatchCapRows.lean)与[列](lean/Counting/Complements/MatchCapCols.lean)的上界

$$
 R\le4(K+2),\qquad E\le i,\qquad S\le4i+z_iN_i,
 \qquad z_i=\mathbf1_{2i=T}.
$$

计入 $R$ 的锚点只能是 $q$ 或 $q+1$，不含哨兵。每种值出现至多 $K+2$ 次，每次至多接触两个槽。计入 $E$ 的每段至少用掉一个 $i$。计入 $S$ 的非空段端点只能是 $i$ 或 $i+1$，库存分别为 $i-1,i$，每个字母至多贡献两个端点。中心切口的空段由额外一项覆盖。

当 $j\ge2$ 时，把 $D$ 分成等值对与混合对。由前面的高值相邻次数估计，等值对期望至多为 $e^2 K/j$。每个混合槽在第 $j$ 阶段结束时的投影中对应一处不同的 $q,q+1$ 双向相邻对。为估计其数量，回到**切口 $j$** 重排。此时投影后的段只含 $j$ 和 $q$，锚点中又没有 $q$，故固定边与段内均无混合对。接缝命中须有值为 $q+1$ 的槽端点和值为 $q$ 的段端点。前者数量由切口 $j$ 的行上界控制。对每个这样的槽端点，均匀分配的段在相应一端取 $q$ 的概率，至多为所有段中 $q$ 的总出现次数除以 $N_j$。置换作用于段的编号，因此重复段和单字母段同样适用。再对原排列取平均，重排双射保证首轮筛选后的均匀分布不变。于是[混合对期望](lean/Counting/Complements/MatchMixed.lean)至多为

$$
 \frac{4(K+2)^2}{N_j}\le\frac{64K}{j},
 \qquad N_j\ge(j-1)K/2.
$$

当 $j=1$ 时直接用 $D\le R\le4(K+2)$。因此[所有切口](lean/Counting/Complements/MatchCloseBound.lean)均满足 $\mathbb E_*D\le(e^2+64)K/j$。由 $N_i\ge jK/2$、$i\le2j$、$2j\le K$ 和 $\mu_i\le2$，有 $R+S\le12K+z_iN_i$，代入矩形上界得

$$
 B(C)\le 4D/K+48/j+2z_i,\qquad
 \mathbb E_*B(C)\le(4e^2+304)/j+2z_i.
$$

中心项至多出现一次，故按调和级数[求和](lean/Counting/Complements/MatchCrossLog.lean)即得结论。特别地，

$$
 \Pr_*(W\le K+2,U\le K+3)=\tfrac12\Pr_*(U\le K+3)
 +O((1+\log K)/\sqrt K).
$$

由 $\sqrt K\le2\sqrt m$、$B_*\le(4e^2+306)E_K$ 和 $\delta_K\le(282+44e^2)E_K/\sqrt K$，[Lean](lean/Counting/Complements/MatchThirdRate.lean) 还给出总变差与通过概率绝对误差的共同上界 $(8850+156e^2)E_K/\sqrt K$。这是加性误差界。下面单独估计第三轮自身的通过概率。

### 允许其余计数随重排变化的比较定理

现在研究 $U$ 自身的分布。难点在于，重排一段来抽取某一项时，同一距离的其他项也可能发生变化。

在有限均匀样本空间上，设 $Y=s+\sum_i X_i$，各项均为非负整数，另有观察值 $Z$。取权重 $u_i$，其和为 $m\ge1$。对每个 $i$，假设可以如下抽取 $(Z,X_i,Y)$ 的联合分布。先抽原对象，再抽均匀匹配 $\sigma$，返回

$$
 (Z_\sigma,S_A(\sigma),d_\sigma+S_A(\sigma)).
$$

主矩阵 $A$ 和辅助矩阵 $C$ 可以依赖原对象和 $i$。固定原对象和 $i$ 后，要求 $(Z_\sigma,d_\sigma)$ 由得分 $S_C(\sigma)$ 决定。记 $\mu$ 为 $A$ 的匹配均值，$L$ 为重叠项加上 $\mu$ 乘拥挤度。在 $B(C)$ 的定义中使用主矩阵 $A$。保留 $Z$ 并把 $Y$ 替换为独立的均值 $m$ 的泊松变量，所得联合分布与原联合分布的总变差距离至多为

$$
 \mathcal E=\frac{7\mathbb E s}{\sqrt m}+
 \sum_i\mathbb E\left[
 \frac{2L}{m}+\frac{7|u_i-\mu|}{\sqrt m}+\frac{14 B(C)}{\sqrt m}
 \right].
$$

**证明。** 将以 $Z$ 为下标的 Stein 算子拆成各项 $u_i f_Z(Y+1)-X_i f_Z(Y)$ 和余项 $-s f_Z(Y)$。第 $i$ 项的期望按假设重抽。把 $(Z_\sigma,d_\sigma)$ 一起作为观察值，观察到 $(z,d)$ 时使用函数 $k\mapsto f_z(d+k)$。平移后两个一致上界保持不变。强制匹配一个格子时，只有辅助得分发生变化才可能改变观察值，故可沿用前面的影响估计。均值偏差贡献至多 $7|u_i-\mu|/\sqrt m$。逐项求和，对余项使用函数上界，即得[比较定理](lean/Counting/Complements/MatchMoving.lean)。整个推导只用各项分别重抽的分布恒等式。

**应用。** 取 $Y=U$、$Z=H$，原有各切口均取 $u_i=2$。令 $X_i$ 统计取值为 $i,T+2-i$ 的双向相邻对。对每条和为 $T+2$ 的边，较小一端至少为二。按较小端归类，$T$ 偶数时余项 $s$ 只计中心等值对，$T$ 奇数时只计较小端为 $(T+1)/2$ 的双向对。

切口 $i$ 处沿用第二距离的端点标记，把标记的锚点值换成 $T+2-i$，得到 $A$。字母 $i$ 在段内，另一端是锚点，所以 $X_i$ 的每次命中都在接缝上。对其余和为 $T+2$ 的边另行计费，取其接缝矩阵为 $C$，空槽两端的直接边也要计入。于是 $d_\sigma$ 为固定边和段内费用加上 $S_C(\sigma)$，同时 $H$ 保持不变。整段重排双射即给出[所需的分布恒等式](lean/Counting/Complements/MatchLead.lean)。

把本次应用的 $\mathcal E$ 记作 $\mathcal E_3$。令 $P,Q$ 为相互独立且与 $H$ 独立的均值 $m$ 的泊松变量，由[边际比较](lean/Counting/Complements/MatchMarginal.lean)和[乘积分布比较](lean/Counting/Complements/MatchProduct.lean)得

$$
 d_{\mathrm{TV}}(\mathcal L_*(H,U,W),\mathcal L_*(H,Q,P))
 \le (8850+156e^2)E_K/\sqrt K+\mathcal E_3.
$$

先保留 $(H,U)$ 替换 $W$，再对 $P$ 取平均，将所得关于 $(H,U)$ 的测试代入边际比较即可。这里仍须估计 $\mathcal E_3$。前面得到对数上界时使用的主矩阵和辅助矩阵与这里不同。

### 前三轮筛选的相对渐近枚举

令 $T=K+2$。记 $D^{(3)}_{K,t}$ 为满足相邻约束并通过 $T,T+1,T+2$ 三个距离容量检验的排列数。则对 $0\le t\le K$ 一致有

$$
 D^{(3)}_{K,t}\sim V_{K,t}A_{K,t}/4.
$$

更强地，$K\ge6$ 时，首轮通过后 $(H,U,W)$ 与 $(H,Q,P)$ 两个联合分布的总变差距离至多为 $(22898+356e^2)E_K/\sqrt K$。因此可以保留首轮全部记录，同时把后两个计数替换为独立泊松变量。这里尚未加入更远距离的约束。

**均值与拥挤度。** 沿用前面允许余项变化的比较定理。记 $j=i-1$、$B=K+1-j$、$q=T-j$、$N=1+t+jB$。以 $a,b$ 表示标记锚点值 $q+1$ 的两个方向的行标记总数，以 $u,v$ 表示标记端点值 $i$ 的列标记总数。则 $j\le B$、$jB\le N\le jB+3B$、$a,b\le B+1$、$u,v\le j$。当 $j=1$ 时，标记的锚点值是 $T$，库存为 $t\le K$。当 $j\ge2$ 时，标记值出现 $B+1$ 次。此时丢失行标记意味着锚点紧邻一个低值字母，它至多为 $j$，由相邻和约束又至少为 $j-1$。这两种情况分别对应和为 $T+1$ 或 $T$ 的相邻对。令 $Y_l$ 为首轮第 $l$ 阶段的命中数，$X$ 为 $Y_{j-1}$ 加上较小端为 $j$ 的第二距离相邻对数。结合原有列估计，得到

$$
 2B\le a+b+2X,\qquad 2j\le u+v+2Y_i.
$$

在首轮通过的条件下，$\mathbb E_* X\le4$。这是因为在切口 $j$ 用第二距离原矩阵重排，后一个加数的期望至多为二。现在 $\mu=(au+bv)/N\le4$，拥挤度至多为 $6/j$。展开非负乘积 $(B+1-a)(j-u)$ 和 $(B+1-b)(j-v)$ 得

$$
 2N-au-bv\le6B+2jX+2(B+1)Y_i.
$$

另一方向有 $au+bv-2N\le2j$。故 $j\ge2$ 时 $|2-\mu|\le(8+2X+4Y_i)/j$，$j=1$ 时直接用 $|2-\mu|\le2$。于是[均值偏差的期望](lean/Counting/Complements/MatchLeadSum.lean)以及均值乘拥挤度均至多为 $24/j$。

**重叠与余项。** 每个双标记列至少用掉一个 $i$，故重叠项至多是双标记行数乘 $2j/N\le4/K$。当 $j\ge2$ 时，双标记行对应第 $j$ 阶段投影中相邻的两个 $q+1$。删除第 $j$ 阶段的字母仍保留这些相邻对，因此前面的高值相邻次数估计给出期望上界 $e^2K/(j-1)$。当 $j=1$ 时，标记的槽端点至多有 $2(K+2)$ 个。因此[重叠项期望](lean/Counting/Complements/MatchLeadOverlap.lean)至多为 $(8e^2+16)/j$。

[中心余项](lean/Counting/Complements/MatchLeftover.lean)的期望至多为 $4(e^2+64)$。偶数 $K$ 时投影到第 $K/2$ 阶段，保留所有中心等值对，得到上界 $2e^2$。奇数 $K$ 时投影到第 $(K+1)/2$ 阶段，保留中心混合对，由混合对估计得上界 $128$。

**变化的接缝。** 去掉主矩阵命中只会降低辅助费用，故原端点上界 $R,S$ 仍适用。主矩阵和辅助矩阵同格命中必须发生于相反两端，按锚点在前的顺序，取值为 $(q+1,i)$ 和 $(q,i+1)$。因此乘积的支撑仍在由 $D,E$ 确定的矩形内。改用 $\mu\le4$ 得 $B(C)\le4D/K+96/j+4z_i$，[期望之和](lean/Counting/Complements/MatchLeadSum.lean)至多为 $(4e^2+352)(1+\log K)+4$。

记 $L_0=1+\log K$。由以上四项估计及 $m\ge1$，

$$
 \mathcal E_3\le\frac{L_0}{\sqrt m}
 [2(8e^2+40)+7\cdot24+14(4e^2+356)+28(e^2+64)]
 \le (14048+200e^2)E_K/\sqrt K.
$$

这就证明了[边际误差界](lean/Counting/Complements/MatchMarginalRate.lean)和所述联合分布估计。

**阈值与计数。** 在 $K+1$ 和 $K+2$ 两处应用泊松反射，两个累积概率与二分之一之差的绝对值均至多为 $27/\sqrt m$。相减得 $K+2$ 处单点质量至多为 $54/\sqrt m$。由泊松递推，下一点的质量不会更大。故即使 $K$ 为奇数，[第三轮通过概率](lean/Counting/Complements/MatchThirdHalf.lean)与二分之一之差的绝对值也至多为 $\mathcal E_3+81/\sqrt m$。令

$$
 b_K=(8850+156e^2)E_K/\sqrt K+
 \tfrac12((14048+200e^2)E_K/\sqrt K+81/\sqrt m).
$$

由前面的解耦估计，首轮通过后两项检验同时通过的条件概率 $p$ 满足 $|p-1/4|\le b_K$。逐个排列乘以两个通过指示函数，得到 $D^{(3)}_{K,t}=V_{K,t}F_{K,t}p$。此处回到首轮估计的常数 $r=e^{-2}$ 和 $C=1+1/r$。当 $K\ge6$ 且 $8CE_K\le\sqrt K$ 时，分母为正。展开 $4p(F_{K,t}/A_{K,t}-1)+4(p-1/4)$ 并用 $p\le1$，得到

$$
 \left|\frac{D^{(3)}_{K,t}}{V_{K,t}A_{K,t}/4}-1\right|
 \le 4\frac{16C^2E_K}{r\sqrt K}+4b_K.
$$

见[精确计数与极限](lean/Counting/Complements/MatchThree.lean)、[有限误差界](lean/Counting/Complements/MatchThreeError.lean)和[数值脚本](tools/check_stages.py)中的 `three_log_count(K, t)`。常数较宽松，主要用于证明渐近结论。

### 重叠三元组的联合计数

只看一个距离时，两个方向的联合概率矩阵秩至多为二。把距离增加到两个，这个结论就可能失效。取 $T=10$，间距为 $2,3,7,8,12$，共有 36 个合法排列。行记录递增相邻对中和为 10 和 11 的个数，列记录递减方向的同样两个数。两轴都按 $(0,0),(0,1),(1,0),(2,0)$ 排列。[穷举](tools/check_orientation.py)得到

$$
 \begin{pmatrix}0&2&4&2\\2&0&4&2\\4&4&8&0\\2&2&0&0\end{pmatrix}.
$$

[Lean 内核验证了每一项和行列式](lean/Counting/Complements/MaskExample.lean)。行列式为 128，秩为四。这个例子汇总了不同的相邻对库存。下面改为固定库存，研究不同三元组之间的相关性。

给间距序列加一个只出现一次的哨兵，首尾相接。把每个实际出现的有向相邻对当成一个状态，状态集记为 $V$。以哨兵开头的相邻对为根。固定每个状态的出现次数 $d_{ab}$，包括涉及哨兵的状态。对每个中间字母 $b$，用表 $T_b(a,c)$ 记录三元组 $(a,b,c)$ 的出现次数，行和为 $d_{ab}$，列和为 $d_{bc}$。

**按中间字母分成两组，根的第二个字母放在第二组。** 设 $S$ 是第二个字母在第一组的状态集合。矩阵的行、列分别枚举两组满足边际条件的表，每个元素是符合这两组表的原序列数。则

$$
 \operatorname{rank} K \le \binom{|V|-1}{|S|}.
$$

为什么可以拼接？状态 $(a,b)$ 的出边都由 $T_b$ 决定，入边都由 $T_a$ 决定，两个总数均为 $d_{ab}$。任意拼接都保持平衡，断连的拼接计数为零。状态依次从 $(a,b)$ 转到 $(b,c)$，读出各状态的第一个字母就能唯一恢复原序列，重叠的两项始终一致。

计数可由有向矩阵树定理和 BEST 定理写成行列式。每一行乘上该状态的出度减一的阶乘，再除以各类平行边重数的阶乘之积，从而去掉边标号。把每列拆成分别只在两组行上非零的两列，按多线性展开。只有恰好 $|S|$ 个非根列选第一组时才可能非零。每种选法的贡献是两个子行列式之积再乘一个符号，所以秩至多为选法数。这里没有假设两组独立。

对上一节的距离带，固定相邻对库存后，单项和两项的贡献已知，三项贡献只需累加相应的 $T_b(a,c)$，跳过含哨兵的三元组。这给出了一个条件计数方法。状态种类增加时，秩上界也可能很大，仍需处理不同库存的汇总。

[完整证明](paper/counting/optimal.md#9-rank-bounds-for-transition-tables) · [单词计数与秩界](lean/Counting/Complements/MaskLaw.lean) · [固定相邻对库存的三元组定理](lean/Counting/Complements/MaskBlocks.lean)

### 不固定相邻对库存的联合枚举

现在回到全部相邻和至少为 $T$ 的合法排列。固定 $m$ 个正整数间距的多重集，假设存在合法排列，且 $0\le 2h<T$。我们可以同时计算距离 $T$ 到 $T+h$ 的表示次数分布，**无需逐一指定相邻对的出现次数**。

记 $q=\lfloor T/2\rfloor$。在第 $c$ 阶段插入前切开，其中 $h<c\le q$。记此时已有的排列为 $U_c$。在它的所有可用插槽中，只保留两端属于

$$
 T-c+1,\ldots,T-c+h
$$

的间距值，把其他值和缺失的端点都记为零。按左右端点的有序组合记录各有多少个插槽，得到一张 $(h+1)\times(h+1)$ 的表 $C_c$。

**给定 $U_c$，后面所有行的联合分布只依赖 $C_c$。** 这里沿用前面的行划分。三元组只出现在第 $0$ 到第 $h$ 行，已经固定。以后各行要统计的相邻对中，两个间距都至少为 $c$，相加至多为 $T+h$，所以各自至多为 $T-c+h$。较早出现的低间距都小于 $c$，较早的高间距又都大于 $T-c$，因而只有表中保留的那些高间距还可能参与。相邻两个高间距之间必有可用插槽，因此没有漏掉需要记录的旧边。

插入时按各类插槽的数量加权。插入高间距会把一个插槽分成两个，插入低间距会耗掉一个插槽，产生的相邻对也随即固定。高间距之间的相邻对可能被拆开，必须到最后再统计。转入下一阶段时，把最旧的值 $T-c+h$ 改记为零，合并相同类型。整张表的每个位置只有 $0$ 到 $m+1$ 这些可能值。于是对任意两组实值检验函数，分别检验早期排列和后续各行，得到

$$
 \operatorname{rank}\left(\mathbb E[G_x(U_c)F_y(Y_c,\ldots,Y_q)]\right)_{x,y}
 \le (m+2)^{(h+1)^2}.
$$

证明只需按表的取值求和，每张表贡献一个列向量乘一个行向量。这个结论允许切口两侧紧挨着，不要求独立。

初始阶段只含不超过 $h$ 或不小于 $T-h$ 的间距。把超过 $T+h$ 的值合为一类，最后乘回多重排列数。依次追加间距时，记住剩余库存、最后两项、已经形成的可用插槽和各距离计数器，就能合并未来更新相同的前缀。对固定 $h$，每一步需要考虑的状态数关于 $m$ 是多项式。阶段内的新高间距会增加一个临时端点类型，所以阶段之间的秩界不能直接当作整个算法的运行时间。

最短标尺取 $K=6,t=3$ 时，749537153164800 个相邻和合法的排列中，有 738451316526000 个同时满足距离 8、9 的限额，约占 98.52%。这里没有限制更大的距离。

[完整推导](paper/counting/optimal.md#10-joint-enumeration-without-fixing-adjacent-pairs) · [Lean 联合生成函数](lean/Counting/Complements/FrontPGF.lean) · [Lean 秩界](lean/Counting/Complements/FrontRank.lean) · [整数实现和测试](tools/check_frontier.py)

### 保留整个早期子词要付出多大代价

[第 11 节](paper/counting/optimal.md#11-a-rank-separation-between-row-statistics-and-the-early-word)比较了两个联合概率矩阵。列都记录切口后的各行，区别在于左侧保留多少信息。

* 只记录切口前各行时，秩至多为 $(m+1)^{3(h+1)}4^{h+1}$。把词拆成早晚交替的连续段，按两端类型的出现次数分组，再用欧拉回路计数拼接。早期段内部的高高相邻对可能落在最后一行，必须单独记录。
* 保留整个早期子词时，令 $e(h)$ 为使秩对所有合法库存和切口均不超过 $C_h(m+2)^{e(h)}$ 的最小非负整数。常数 $C_h$ 可以随带宽变化。我们证明了

$$
 \binom{h}{2}\le e(h)\le\binom{h+2}{2}.
$$

因此二次项的系数是 $1/2$。上界来自插槽的左右对称性。把两种方向的计数相加，插入新间距时只需知道选中的无序端点对。以 $K=8,t=4,h=1$ 为例，合并后，后期单次插入结束时的状态数峰值从 833139 降到 98620，所有 203 个计数桶逐项一致。

下界利用了删除间距后留下的相邻对。取 $T=8h+4$，高间距为 $a_i=T-1-i$，低间距为 $\ell_i=h+1+i$，其中 $0\le i<h$。对每个 $i<j$，给一个可以独立取 $0,\ldots,n$ 的参数 $X_{ij}$。从一个 $T$ 开始，追加 $X_{ij}$ 个 $(a_i,\ell_i,a_j,T,T)$ 和 $n-X_{ij}$ 个 $(a_i,\ell_i,T,a_j,T)$。库存不随参数改变。删掉低间距后，两个端点都在 $\{a_i,a_j\}$ 中的相邻对恰有 $X_{ij}$ 个。

现在考察同一库存的任意合法排列。每份 $\ell_i$ 若同时接触集合中的两个元素，删去它后就留下一个相邻对。即使两端相同也要计入。若它与 $a_i$ 的总接触数已达到它的份数，那么它与 $a_j$ 的总接触数就不能超过这些相邻对的数量。用这一不等式分别测试每个坐标，得到对角线全为正的三角矩阵，秩为 $(n+1)^{\binom{h}{2}}$。这是一般库存的最坏情形，尚不能推出最短标尺的特定库存也需要这么高的秩。

只记录各行时，线性指数也无法普遍降为次线性。取 $T=2h+6$，观察相邻的两行 $h+1$ 和 $h+2$。第 $i$ 种高间距 $h+5+i$ 有 $n$ 份，最多接触 $2n$ 个邻居。要求它在前一行有 $2x_i$ 次接触、后一行有 $2(n-y_i)$ 次接触，就必须有 $x_i\le y_i$。每个 $x=y$ 都能用相同库存的合法词实现。因此按坐标偏序排列后，得到对角线全为正的三角矩阵。当 $m=8hn+1$ 时，秩至少为 $(n+1)^h$。

为什么拼接时没有假设各段独立？把每个早期段的起点和终点分成两类顶点，另设一个根。首尾早期段可以为空，没有晚期段时用一个根自环装下整个词。把起点频数、终点频数和末行的高高对贡献固定下来。对每种有向边，按经过顺序保存段列表。分别收集合法词实际出现过的早期列表系统和晚期列表系统，去重后交叉配对。每个起点的入边来自晚期、出边来自早期，终点则相反，所以频数相同就保证入度等于出度。

配对后可能不连通。每对列表的权重是从根出发用完所有边的顶点轨迹数，无轨迹就给零。顺着轨迹依次取出各列表的下一段，就唯一复原一个词。反过来，把词切开即可读出轨迹和列表，重复段无需再乘阶乘。[Lean 拼接证明](lean/Counting/Complements/PieceAssembly.lean)由此把原来的均匀平均写成加权和。[相邻两行的下界](lean/Counting/Complements/PieceLower.lean)也使用同一均匀分布。

令 $d(h)$ 为只保留行统计量时，使秩一致地不超过 $C_h(m+1)^{d(h)}$ 的最小非负整数次数。固定 $h$ 让 $n$ 增大，上面的相邻两行例子排除了所有小于 $h$ 的次数。结合上界得到 [$h\le d(h)\le 3(h+1)$](lean/Counting/Complements/PieceExponent.lean)。把 $m+1$ 换成 $m+2$ 只影响常数。由于 $\binom{8}{2}=28>27$，此后左侧每步至少增加 8，右侧只增加 3，所以当 $h\ge8$ 时，[严格有 $d(h)<e(h)$](lean/Counting/Complements/PieceSeparation.lean)。这里比较的是所有库存上的统一次数，不能直接推出算法运行时间。

### 怎样把窄带计数的指数降到线性

[第 12 节](paper/counting/optimal.md#12-a-signed-transfer-with-linear-dependence-on-bandwidth-in-the-exponent)给出一个实际算法。给定 $m$ 个间距的库存，在 $2h<T$ 时，计算距离 $T$ 到 $T+h$ 的完整联合直方图需要 $(m+2)^{O(h+1)}$ 次算术运算。此前插槽表的状态数上界是 $(m+2)^{O((h+1)^2)}$。改进来自不再记录每对端点一起出现的次数。

先把两端用一个足够大的特殊间距连成圆。所有有贡献的三元组都在阶段不超过 $h$ 的连续段里，因此可以先计算段内贡献，只让首尾参与拼接。若没有更晚的间距，直接在原词上按库存和末两项递推即可。否则，依次放入早期段和晚期间距。每个顶点有一个出端和一个入端，同色端点才能相配。只要求各端点都配好会把多个互不相连的环也算进来。

固定一个晚期顶点为普通色。其他顶点可选普通色或带符号的颜色。带符号的顶点每个贡献负号，再乘上这些顶点之间的置换符号。于是每个长为 $l$ 且不含固定顶点的环都有两种颜色选择，合计权重 $1+(-1)^l(-1)^{l-1}=0$。最后只留下一个环。去掉特殊间距就恢复原词。正文给出了重复段与相同间距的标号因子。

普通端点按类型保存重数。带符号端点若在同一侧出现两个完全相同的后续选择，相应行列式就有相同的两行或两列，贡献为零。因此每侧只需保存一个有序集合，排序时乘上置换符号。晚期每侧至多有 $h+2$ 种端点，得到指数关于带宽的线性上界。

[实现与对照测试](tools/check_signed.py)在 4801 组五间距输入上与穷举一致。对于 $K=6,t=3,h=1$，两套递推的 75 个计数桶逐项相同。Lean 已检查[环抵消](lean/Counting/Complements/SignedCover.lean)、[重复端点消去](lean/Counting/Complements/SignedMatching.lean)和[展开与重排](lean/Counting/Complements/SignedStep.lean)。

### 怎样核对重复段和多环的计数

在至少有一个晚期间距时，从特殊间距处切开它所在的块，得到原词的早期前缀和后缀。中间只剩两种对象，即单个晚期间距和非空的内部早期块。中间序列必须以晚期间距开始和结束，而且两个早期块不能相邻。这些条件使切分和拼接互为逆操作。前缀与后缀都允许为空。

设连同特殊块一共有 $k$ 块，内部相同块的重复阶乘之积为 $D_b$，相同晚期间距的重复阶乘之积为 $D_l$。内部块有 $(k-1)!/D_b$ 种不同的生成顺序。对每种顺序，一个给定的拼接结果有 $D_b D_l$ 种标号方式。再算上特殊块在生成顺序中的 $k$ 个可选位置，恰好得到 $k!D_l$，相同块的因子完全消掉。

[Lean 的图计数定理](lean/Counting/Complements/SignedGraph.lean)对所有环上的边检查合法性并累计贡献，包括不经过特殊间距的环。只要筛选条件只看最终的距离统计，同一个多环覆盖的权重就与着色无关，因此抵消依然成立。定理允许任意布尔筛选条件，选取一个指定向量就得到该桶的精确数量。

[超大间距合并定理](lean/Counting/Complements/SignedBlank.lean)把所有超过 $T+h$ 的间距合并为 $T+h+1$，并单独保留特殊间距。程序还会把特殊间距一起合并。若原本有 $B$ 个超大间距，恢复时就多出 $B+1$ 种指定特殊间距位置的方法。

### 为什么合并历史不会漏掉相关性

固定未来各点的颜色，把还没配对的旧端点放在矩阵前面，尚未出现的顶点按到达顺序排在后面。若有 $p$ 个旧出端，必有 $p$ 个旧入端。旧端之间不能再配对，所以左上角是 $p$ 阶零矩阵。普通色计算矩阵的积和式，带符号色计算行列式。

新顶点到达时有四种选择。两端都等待，零矩阵的边长变成 $p+1$。只匹配出端或只匹配入端，边长不变。两端都匹配，边长变成 $p-1$。每次都少一个未来顶点。没有未来顶点时，只有旧端点也全部用完才贡献一。两端同时匹配时，删去第一次匹配占用的旧列后新列的编号从 $p$ 降到 $p-1$，所以带符号色还要额外乘一次负号。[Lean 递推证明](lean/Counting/Complements/SignedRun.lean)覆盖了这四个分支。

同一切口上，如果两段历史给出相同的普通端点重数和带符号端点集合，那么对每一种未来着色，按类型排序并计入符号后，两者的后续贡献都相同。先合并历史再对未来着色求和就有了依据。这里要求各历史面对相同的未来权重表，生成块时也必须保留剩余库存等信息。

[未压缩递推的计数定理](lean/Counting/Complements/SignedPolynomial.lean)已经从矩阵递推证明到真实的有效排列数。它要求库存按非降序排列、间距均为正、存在晚期间距且 $2h<T$。对每条合法边 $i\to j$，在矩阵第 $j$ 行、第 $i$ 列放一个单项式，指数向量记录这条边贡献的各个距离命中数。禁边和对角元都填零。

选出不含根的顶点集 $S$，在 $S$ 上算行列式，在补集上算积和式，两者相乘后再乘 $(-1)^{|S|}$。对所有 $S$ 求和时，一个长为 $d$ 的环若被选中，就贡献符号 $(-1)^d(-1)^{d-1}=-1$。因此根所在环之外只要还有一个环，选与不选它的贡献就相消。最后补上固定的命中数，再按完整向量筛选系数。这一步允许任意联合筛选条件，无需假设各距离独立。

[切口合并定理](lean/Counting/Complements/SignedRecursive.lean)已把矩阵递推与端点压缩接起来。若每种普通端点重数至多为 $N$，每个距离计数器取 $0$ 到 $m$，则晚期端点和计数器的[编码空间大小](lean/Counting/Complements/SignedSweep.lean)为

$$
 (N+1)^{2(h+2)}4^{h+2}(m+1)^{h+1}.
$$

其中包含不可达的编码。Lean 尚未从图计数公式一路验证到程序的所有切口，也未覆盖把特殊间距一起合并的优化和总运行时间。全早期分支的[逐个添加间距递推](lean/Counting/Complements/SignedWindow.lean)已单独验证。窄带条件仍然限制了它在相对渐近枚举中的应用。

## 随机选出的最短标尺是什么样

把间距按 $\sqrt{2m}$ 缩放。单个典型间距在 $(0,1)$ 上的极限密度为 $2x$。已知当前间距为 $x$，下一个间距在 $(1-x,1)$ 上均匀分布。因此短间距之后通常会跟着长间距。定理 4 还证明，在适当取整后，即使连续观察 $o(m^{3/40})$ 个间距，随机位置的窗口分布与这个马尔可夫模型的总变差距离仍趋于零。

[经验平均集中定理](paper/statistics/empirical.md)研究随机抽到一把最优标尺后，在这把标尺上依次移动窗口所得的平均值。给定 $\varepsilon>0$，对 $1\le r=o(m^{3/40})$ 和任一预先确定、绝对值至多为 1 的检验函数，平均值偏离舍入链预测超过 $\varepsilon$ 的标尺比例至多为 $2\exp(-c_\varepsilon m/r)$。检验函数可依赖起点和窗口内容。这个结论已由 [Lean](lean/Probability/Windows/Exponential.lean) 验证。

## 单把标尺上窗口频率的三个极限

令 $c$ 为距离容量的线性主项系数。在定理 1 的假设下，对抽到的一把标尺，统计所有完整滑动窗口的经验分布，并与舍入链的窗口分布计算总变差距离。[分类定理](paper/statistics/window-transition.md)给出以下极限。

| 窗口长度 | 总变差距离的极限 | Lean |
| --- | --- | --- |
| 1 | $0$ | [单间距](lean/Probability/Windows/FullEvent.lean) |
| 2 | $e^{-c}c^{\lfloor c\rfloor}/\lfloor c\rfloor!$ | [相邻间距](lean/Probability/Pairs/PairProbability.lean) |
| 至少 3 | $1$ | [任意长窗口](lean/Probability/Windows/LongSupport.lean) |

当 $c=1$ 时，中间值为 $1/e$。前两行任给固定正容差，例外比例随 $K^2$ 指数衰减。第三行对所有合法标尺及任意长度 $r\ge3$ 一致成立。若没有完整窗口，约定输出全零向量。

[窗口总变差定理](lean/Probability/Windows/WindowTransition.lean)对同一把标尺同时控制所有正整数长度。长度二时已[证明](lean/Probability/Pairs/PairSup.lean)网格正亏损之和等于对所有事件取上确界的总变差距离。

## 相邻间距对的泊松分布

[补充定理](paper/statistics/pair-occupancy.md)考虑 $f(d)=cd+O(d^{1-\alpha})$，$c,\alpha>0$，$K=\lfloor(3n/c)^{1/3}\rfloor$。均匀抽取一把区间标尺。对每个满足 $1\le i,j\le K+1$ 和 $i+j\ge K$ 的有序对，记录间距 $i$ 后面紧跟间距 $j$ 的次数，包括零次。给每种有序对相同的权重，得到一张出现次数的分布表。

[Lean 主定理](lean/Probability/Pairs/PairPoisson.lean)证明这张表与参数为 $c$ 的泊松分布的总变差距离趋于零。任给固定容差 $\varepsilon>0$，距离至少为该容差的标尺比例至多为 $C e^{-aK^2}$，其中 $a>0$。例如当 $c=1$ 时，未出现的有序对所占比例趋于 $1/e$。这里按有序对类型等权统计，[下标证明](lean/Probability/Pairs/PairIndex.lean)核对了实际标尺上的先后顺序与重叠窗口。

### 随机抽一个窗口和统计整把标尺有什么区别

先抽标尺再抽一个位置，得到的是许多标尺混合后的分布。只抽一把标尺并统计上面所有窗口，得到的是单把标尺的经验分布。即使前者接近目标分布，后者也可能遗漏许多目标窗口。

[区间模型的增长窗口定理](lean/Probability/Windows/GrowingInterval.lean)适用于 $f(d)=cd+O(d^{1-\alpha})$，其中 $c,\alpha>0$。记 $K=\lfloor(3n/c)^{1/3}\rfloor$、$z=\sqrt{\log K}/5$。固定 $\varepsilon>0$，充分大的 $n$ 和 $1\le r\le\min(\varepsilon,1)z/400$ 下，间距不足 $r$ 个或滑动平均与舍入链期望相差超过 $\varepsilon$ 的比例至多为 $3\exp(-9cK^2/(4z^2))$。检验函数取值于 $[-1,1]$，可随 $n$ 改变，须在抽样前选定。不同检验可以有不同的例外集。

若先均匀抽标尺，再均匀抽一个合法起点，$1\le r=o(z)$ 时，[窗口的边缘分布](lean/Probability/Windows/IntervalMarginal.lean)与目标分布的总变差距离趋于零。间距不足时输出零向量。另一个[同时控制定理](lean/Probability/Windows/IntervalCoarse.lean)沿用上段的定量范围。预先把窗口分成至多 $B=cK^2/z^2$ 类，则除去至多 $3e^{-B}$ 比例的标尺，其余标尺都有完整窗口，且同一把标尺上所有类别子集的经验频率与目标概率相差均不超过 $\varepsilon$。抽样后可以挑选类别子集，分类规则须事先固定。

[单间距定理](lean/Probability/Windows/FullEvent.lean)允许同时检验任意整数间距事件。固定 $\varepsilon>0$，存在 $a>0$，使得间距不足一个或完整经验分布与目标分布的总变差距离超过 $\varepsilon$ 的比例至多为 $3e^{-aK^2}$。

[三间距分离定理](lean/Probability/Windows/TripleSupport.lean)给出相反方向的极限。对每一把合法标尺，三个连续间距的完整经验分布与目标分布的总变差距离一致趋于 1。关键是允许看过标尺后选取事件，即取这把标尺上出现过的三元组并加入零向量。这个事件的经验概率为 1，而其目标概率一致趋于 0。上文趋于 0 的边缘总变差距离是在对标尺取平均之后计算的。

## 幂律容量和直径常数

把距离上限改为 $f(d)\sim cd^p$，记 $D_f(n)$ 为放置 $n$ 个刻度所需的最小直径。对 $0<p\le1$，下面用 $C(p)$ 表示归一化直径的极限。这个符号与前文的区间计数 $C(n)$ 含义不同。

对全部 $0<p\le1$ 和 $f(d)\sim cd^p$，[有限线性规划公式](paper/diameter/grid-constant.md)给出 $D_f(n)/(n(n/c)^{1/(p+1)})$ 的极限，并能把理论相对误差压到任意小。规划规模可能很大。van Doorn 与 Gupta 已陈述极限存在且连续，这里的贡献是给出常数的双侧逼近。[Lean 极限](lean/Diameter/Grid/CellConstant.lean) · [精度定理](lean/Diameter/Grid/CellPrecision.lean)

[有限线性规划与直径上下界](paper/diameter/grid-program.md)适用于 $0<p\le1$ 的幂函数包络。下界用共同随机偏移压缩点集，上界将每个距离的候选点对分成四个匹配，避免假设共享端点的事件独立。[Lean 证明](lean/Diameter/Construction/CellSpan.lean)

[指数稳定性](paper/diameter/grid-stability.md)给出 $0<p<q\le1$ 时 $|\log C(q)-\log C(p)|$ 的显式上界。[Lean 证明](lean/Diameter/Grid/CellStability.lean)

### 指数接近零时

这里先固定 $p>0$，让刻度数趋于无穷，得到 $C(p)$。再考察 $p$ 趋近于零时这个常数的变化。若 $p$ 随刻度数一起变化，不能直接套用这些结论。

[小指数极限](paper/diameter/grid-zero.md)为 $\lim_{p\downarrow0}C(p)=1$。[Lean 证明](lean/Diameter/SmallExponent/CellZero.lean)

[双网格构造](paper/diameter/grid-mixture.md)证明 $0<p<1$ 时 $C(p)<1$。[Lean 证明](lean/Diameter/SmallExponent/CellStrict.lean)

[小指数一阶渐近式](paper/diameter/grid-first-order.md)为 $1-C(p)\sim p\log(1/p)$。正文与 Lean 均包含重复刻度、短距离冲突和取整误差。[Lean 证明](lean/Diameter/SmallExponent/CellFirstOrder.lean)

[零点展开的线性余项](paper/diameter/grid-linear-error.md)给出 $C(p)=1-p\log(1/p)+O(p)$。在 $0<p\le1/48$ 上有显式双侧误差界。[Lean 证明](lean/Diameter/SmallExponent/CellLinearError.lean) · [最优点集陈述](lean/Diameter/SmallExponent/CellRulers.lean)

[加权平移下界](paper/diameter/grid-second-order.md)证明 $\liminf_{p\downarrow0}(C(p)-1-p\log p)/p\ge 1/2$。尚未确定该比值的极限。[Lean 证明](lean/Diameter/SmallExponent/ShiftSecond.lean)

## 次线性幂律

[次线性附稿](paper/diameter/sublinear.md)证明，若 $f(d)\sim cd^p$、$c>0$ 且 $1-10^{-9}\le p<1$，则

$$
D_f(n)\sim \frac{c}{p+2}\left(\frac{(p+1)n}{c}\right)^{(p+2)/(p+1)}.
$$

[Lean 证明](lean/Diameter/SublinearBounds/SublinearAsymptotic.lean)也包含端点 $p=1$。这里仅处理 1 左侧的一个很小区间，更小的正指数不在本定理范围内。

## 超线性情形的精确结论

[第三部分](paper/diameter/superlinear.md)研究更一般的上限 $f(d)\sim cd^p$，其中 $p>1$、$c>0$，不要求单调。[van Doorn 和 Gupta 的定理 1](https://arxiv.org/abs/2612.08564)给出了最小直径的渐近主项。这里的定理 5 证明对每个这样的函数，从某个规模起，最小直径恰好等于把最便宜的 $n-1$ 个间距相加的结果。若 $n-1=\sum_{i=1}^K f(i)+t$ 且 $0\le t<f(K+1)$，则

$$
D_f(n)=\sum_{i=1}^K i f(i)+(K+1)t.
$$

当 $t=0$ 时，定理 6 还给出了相对计数公式。对这些间距作均匀随机排列，条件是每两个相邻间距之和至少为 $K+1$。违反其他任何距离限制的比例至多为 $\exp(-\Omega(K^p))$。[定理 5、6 的点集证明](lean/Diameter/Superlinear/PowerMarks.lean)已用 Lean 验证。这里按平移去重，互为镜像且不同的标尺分别计数。新证明直接控制重叠窗口，去掉了旧版 PDF 误差指数中的对数损失。[补充论证](paper/diameter/sharpness.md)给出了同阶下界，[双侧界的 Lean 证明](lean/Diameter/Rejection/SharpRejection.lean)通过逐次插入来比较二项分布，不要求插入事件独立。拒绝比例为 $\exp(-\Theta(K^p))$，尚未确定最优指数常数。

## 核验和范围

Lean 源码按主题分为[基础定义](lean/Foundations)、[计数](lean/Counting)、[概率](lean/Probability)和[直径](lean/Diameter)。[证明导读](lean/Guides)集中解释各部分的证明思路。以区间精确计数为例，文件 [ShortTotal.lean](lean/Counting/Exact/ShortTotal.lean) 的导入路径是 `Counting.Exact.ShortTotal`，定理名仍为 `LMTransfer.interval_count`。

只核查第 5 问时，运行 `python lean/rebuild.py PATH_TO_MATHLIB Problem5`，将路径换成本机的 Mathlib 目录。[计数入口](lean/Problem5.lean)列出 31 条定理的陈述和公理依赖。其他研究主题见[总入口](lean/MainResults.lean)。参见[环境要求](lean/README.md#reproduce-the-checks)和[中文复现指南](paper/counting/exact-transfer.zh-CN.md#复现与引用)。

运行 [`python tools/check_tours.py`](tools/check_tours.py) 可穷举小型基础图的入边、出边配对，核对欧拉回路与有向生成树的计数关系，并穷举二阶和三阶方块的配对，核对概率质量与二阶阶乘矩。程序没有穷举所有标尺，渐近结论依赖正文证明。

[点集计数定理](lean/Counting/Optimal/PointCount.lean)把最小坐标固定为零，再按反射取等价类，证明充分大时定理 3 的对数计数误差至多为 $120m^{37/40}$。[窗口定理](lean/Probability/Windows/OrientationRule.lean)证明了选向与抽样的双射，以及定理 4 的两个总变差极限。它允许每个等价类任选一个方向。

### 概率模型与辅助定理

[连续链构造](lean/Probability/Markov/ChainSeed.lean)从初始密度 $2x$ 和独立均匀随机变量出发。[连续检验定理](lean/Probability/Markov/SeedStep.lean)证明每个固定正窗口长度对应的同一个概率测度满足所有网格概率公式。对固定有界连续检验和固定正容差，例外比例至多为 $2e^{-cm}$。第一部分的 [Lean 证明](lean/Counting/Interval/LinearCount.lean) 已覆盖定理 1 的全部容量假设。证明分为[区间计数上界](lean/Guides/interval.md)和[截断链下界](lean/Guides/linear-lower.md)。[定理 2 的概率极限](lean/Probability/Windows/IntervalProbability.lean) 涵盖间距个数和每个固定有界连续窗口检验。[窗口公式](lean/Probability/Windows/WindowIdentity.lean) 核对了顺序和分母。六项主结论的 [Lean 入口与覆盖范围](lean/README.md) 单独列出。

[分区定理](lean/Probability/Circuits/PartitionLaw.lean)证明有向矩形分区的选取不影响单回路概率，并给出统一误差界。[联合分布公式](lean/Counting/Complements/InventoryJoint.lean)在合法排列非空、所选指标均满足 $1\le i$ 和 $2i<K+1$ 时，给出互补对计数的乘积公式。[远端前缀定理](lean/Probability/Windows/PastLimit.lean)证明，在定理 4 的尺度下，保留起点与远端前缀的联合分布、独立重抽目标窗口，所得联合分布与原分布的总变差距离趋于零。
