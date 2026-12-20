# 如何精确计算线性重数标尺的数量

[中文首页](../../README.zh-CN.md) · [英文定义和证明](exact-transfer.md) · [Python 算例](../../tools/check_transfer.py)

把刻度按从小到大的顺序排好。同一个正整数距离 $d$ 最多只能在刻度对之间出现 $d-1$ 次。计算时要检查**所有刻度对**。例如，间距为 $(2,3,5)$ 的标尺有四个刻度 $0,2,5,10$。距离 5 出现两次，一次跨了两个间距，另一次只跨一个。

## 输入 4 时，三个计数分别是 8、2 和 6

**区间计数。** 在 $\{0,1,2,3\}$ 中，距离 1 被禁止。合法集合包括空集、四个单点集，以及 $\{0,2\}$、$\{0,3\}$、$\{1,3\}$。没有合法的三点集。因此 $C(4)=1+4+3=8$。这里平移得到的不同子集分别计数。

**最短标尺计数。** 现在要求恰好有四个刻度。三个间距都至少为 2，且 2 最多用一次，所以直径至少是 $2+3+3=8$。达到 8 的候选只有三种，逐一检查所有刻度对即可验证它们都合法。

| 间距顺序 | 从零开始的刻度 | 反射后的间距 |
| --- | --- | --- |
| 2，3，3 | 0，2，5，8 | 3，3，2 |
| 3，2，3 | 0，3，5，8 | 3，2，3 |
| 3，3，2 | 0，3，6，8 | 2，3，3 |

第一行和第三行互为镜像，第二行反射后保持不变，所以 $E(4)=2$。直接把三种排列除以二会出错。

**固定直径，允许任意刻度数。** 保持直径 $L(4)=8$，把起点移到零。两个刻度时只有 $\{0,8\}$。三个刻度时，中间刻度可以是 2、3、4、5、6，反射把 2 和 6 配成一对，把 3 和 5 配成一对，4 保持不变，合计三类。五个或更多刻度至少需要四段间距，总长至少为 $2+3+3+3=11$。加上上面的两类四点标尺，共有 $1+3+2=6$ 类。一般情形见[对刻度数求和的证明](../../lean/Counting/Relative/FirstSpanOrbits.lean)。

## 递推需要记住什么

记 $N(m,D)$ 为从零开始、有 $m$ 个间距、直径为 $D$ 的合法标尺数，暂时区分方向。每个距离至多出现 $m$ 次，因为除最后一个刻度外，每个刻度至多是一个该距离刻度对的左端点。因此 $d>m$ 时，次数上限自动满足。

从最右边的点开始，向左逐次添加刻度。每一步都把当前最左端平移到零。固定最终间距数 $m$ 后，只需记录四项信息。

| 符号 | 含义 |
| --- | --- |
| $r$ | 还要添加的间距数 |
| $D$ | 剩余可用的总长度，结束时必须恰好用完 |
| $F$ | 到当前左端点的距离不超过 $m$ 的刻度位置，包括 0 |
| $u_d$ | 距离 $d$ 已出现多少次，记录 $1\le d\le m$ |

在左侧增加间距 $x$ 后，原有刻度对的距离不变。新点到旧点产生的短距离恰为

$$
P_x=\{x+y:y\in F,\ x+y\le m\}.
$$

于是新状态为 $F'=\{0\}\cup P_x$，$u'_d=u_d+\mathbf 1_{d\in P_x}$。被丢弃的远端刻度以后只会离左端更远。这个事实保证了只要四项信息相同，所有后续选择的计数就相同。

例如 $m=3$ 时，先选间距 3，得到 $F=\{0,3\}$。再选 2，得到 $F=\{0,2\}$，距离 2 和 3 各出现一次。此时再选 2 会让距离 2 超限，选 3 则得到表中的回文排列。

## 两个答案怎样从同一递推得到

用 $H_m(r,D,F,u)$ 表示后续的合法方案数。若有 $u_d\ge d$，该状态取零。其余状态满足

$$
H_m(0,D,F,u)=\mathbf 1_{D=0},\qquad
H_m(r+1,D,F,u)=\sum_{x=1}^{D}H_m(r,D-x,F',u').
$$

初值为 $N(m,D)=H_m(m,D,\{0\},0)$。每一项代表一个确定的新间距，分支互不重叠。可以缓存已经算过的状态。当前没有最坏情况下显著快于枚举的证明。

**第一问。** 直径为 $D$ 时有 $n-D$ 种起点，空集另计。$m=0,D=0$ 这一项已经包含所有单点集。

$$
C(n)=1+\sum_{m=0}^{n-1}\sum_{D=0}^{n-1}(n-D)N(m,D).
$$

**第二问。** 取 $n\ge1$、$m=n-1$。从小到大找第一个使 $N(m,D)>0$ 的直径 $D_*$。等间距 $m+1$ 一定合法，所以只需搜索到 $m(m+1)$。记 $P(m,D)$ 为合法间距序列中反转后保持不变的序列数，则

$$
E(n)=\frac{N(m,D_*)+P(m,D_*)}{2}.
$$

回文数需要单独计算。若最便宜的间距分配可以实现，且已完整用满间距 2、3、4 的配额，那么 2 出现一次、4 出现三次。回文至多有一种符号出现奇数次，所以此时 $P=0$。四点例子没有用满间距 4 的配额，不能套用这个简化。

## 复现与引用

两份 PDF 均从当前 Markdown 文稿生成。[构建说明](../../tools/README.md)列出了排版工具和字体。在相同环境下运行 `python tools/build_pdf.py --check` 可检查 PDF 是否与重新生成的版本一致，不会覆盖现有文件。

在仓库根目录使用 Python 3.10 或更新版本运行小规模核对。

```sh
python -B tools/check_transfer.py
```

输出中 `interval 4 8` 表示区间长度为 4 时有 8 个子集。`minimum 4 8 2` 表示四个刻度的最小直径为 8，共 2 个等价类。脚本用穷举交叉核对区间长度 0 到 14、刻度数 1 到 7 的情形。

| 要核对的内容 | Lean 文件 |
| --- | --- |
| 短距离截断与状态转移 | [ShortState](../../lean/Counting/Exact/ShortState.lean) |
| 各分支互不重复，叶子恰为合法序列 | [ShortTree](../../lean/Counting/Exact/ShortTree.lean) · [ShortWords](../../lean/Counting/Exact/ShortWords.lean) |
| 区间集合按起点、间距数和直径分组 | [ShortInterval](../../lean/Counting/Exact/ShortInterval.lean) · [ShortTotal](../../lean/Counting/Exact/ShortTotal.lean) |
| 反射去重与最小直径搜索上界 | [ShortOrbit](../../lean/Counting/Exact/ShortOrbit.lean) · [ShortWitness](../../lean/Counting/Exact/ShortWitness.lean) |
| 通过有限搜索求出最小直径并计算恰有 $n$ 个刻度的等价类数 | [FirstSpan](../../lean/Counting/Exact/FirstSpan.lean) |
| 计算同一直径上允许任意刻度数的等价类总数 | [FirstSpanOrbits](../../lean/Counting/Relative/FirstSpanOrbits.lean) |
| 在指定条件下可直接除以二 | [FreeReflection](../../lean/Counting/Exact/FreeReflection.lean) · [ShortSpan](../../lean/Counting/Exact/ShortSpan.lean) |

按 [Lean 环境说明](../../lean/README.md#reproduce-the-checks)准备 Lean 4.19.0 和指定提交的 Mathlib。只复编本页两条证明链时，在仓库根目录运行以下命令，将路径替换为本机的 Mathlib 目录。

```sh
python lean/rebuild.py /path/to/mathlib4 ShortTotal FirstSpanOrbits
```

复编[总入口](../../lean/MainResults.lean)可查看主要定理的假设与公理依赖。Lean 核验的是形式化陈述，Python 脚本用于独立核对小例子。

引用这组递推公式时，可使用 [BibTeX](../../CITATION.bib) 中的 `rulerTransfer2026`，指向[固定版本的英文证明](https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter/blob/fab1aed7a7d083d90cd69b86848ae98abd9d9514/exact-transfer.md)。稿件尚未经过同行评审。
