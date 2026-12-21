# Goldberg 第二常数

**Xiang Ji**

项目所属单位：北京邮电大学智能信息处理实验室（Intelligent Information Processing Laboratory, Beijing University of Posts and Telecommunications）。

**Lean 形式化首次提交：2026-12-21 · [ad7a781](https://github.com/Jxxxx-2001/goldberg-constants-lean/commit/ad7a781e7aaec5e9baef6fdea9ce0beb978dfbab)。**

[English](README.md) · 中文 · [主要定理](Goldberg/SecondConstant.lean) · [命题核对](verification/Target.lean)

设 $`f`$ 在开单位圆盘上全纯。它的零点满足 $`f(z)=0`$，**1 点**满足 $`f(z)=1`$。若两类点的总重数均为有限正整数且互不相等，以原点为圆心的圆盘至少需要多大半径才能包含所有这些点？

本项目用 Lean 4 证明了最小半径为 $`A_2=\mu`$，其数值约为 $`0.025290026766`$。我们给出了全部极值函数的分类，并定量估计了二重零点分裂为两个不同零点时半径的增量。

## 数学问题

### 第二 Goldberg 常数的定义

记 $`\mathbb{D}`$ 为复平面中的开单位圆盘 $`|z|\lt 1`$。设 $`f`$ 是 $`\mathbb{D}`$ 上的非常值全纯函数。令 $`c`$ 取 0 或 1，记 $`Z_c(f)`$ 为 $`\mathbb{D}`$ 内满足 $`f(z)=c`$ 的所有点组成的集合。这些点的总重数为

```math
N_c(f)=\sum_{a\in Z_c(f)} m_c(a).
```

其中 $`m_c(a)`$ 是 $`f-c`$ 在 $`a`$ 处的零点重数，即满足 $`f^{(k)}(a)\ne 0`$ 的最小正整数 $`k`$。例如，一个二重零点与两个简单零点对应的总重数都是 $`N_0(f)=2`$。

当 $`N_0(f)`$ 与 $`N_1(f)`$ 均为有限正整数且互不相等时，称 $`f`$ 属于函数类 $`F_2`$。对函数的对称性、有界性或边界值均无附加要求。对 $`f\in F_2`$，记 $`\rho(f)`$ 为包含这两类点的**以原点为圆心的最小闭圆盘**的半径。两集合的并集有限且非空，因此最大值存在。

```math
\rho(f)=\max_{z\in Z_0(f)\cup Z_1(f)} |z|.
```

在所有允许函数中对这个半径取下确界，就得到**第二 Goldberg 常数**。

```math
A_2=\inf_{f\in F_2}\rho(f).
```

Goldberg 提出了这一问题 [1]。Jenkins 研究了相关的环域估计 [2]。Blondel、Rupp 和 Shapiro [3] 以及 Batra [4] 先后给出了 $`A_2`$ 的下界。

### Bergweiler–Eremenko 猜想

Bergweiler 和 Eremenko [5] 通过一个独立于上述极小化问题的覆盖构造定义了 $`\mu`$。从复平面去掉 0 和 1，分别记绕 0 和 1 逆时针一周的标准回路为 $`A`$ 和 $`B`$。基本群的子群 $`\langle A^2,B\rangle`$ 所对应的连通覆盖可写成

```math
h:\mathbb{D}\setminus\{-\mu,\mu\}\to\mathbb{C}\setminus\{0,1\}.
```

通过归一化，把两个穿孔放在实轴上关于原点对称的位置，其中 $`0\lt\mu\lt 1`$。填补穿孔后，$`h`$ 全纯延拓到整个单位圆盘。它仅在 $`-\mu`$ 处有一个二重零点，仅在 $`\mu`$ 处有一个简单 1 点。

由 $`\rho(h)=\mu`$ 立即得到上界 $`A_2\leq\mu`$。猜想问的是，无论零点和 1 点的总重数是多少，是否**每个** $`f\in F_2`$ 都满足 $`\rho(f)\geq\mu`$。Eremenko [6] 还讨论了总重数分别为 1 和 2 的特例及其极值函数的结构。

### 与同时镇定问题的联系

控制论中的同时镇定问题研究能否用同一个控制器镇定多个系统。Eremenko [7] 解释了这一问题如何引出指定零点和 1 点的条件。Li、Wang 和 Yu [8，第 293–294 页] 在式（5）中给出比利时巧克力问题离散形式的阈值下界 $`t^\ast\geq A_2`$，并将 Bergweiler 和 Eremenko 提出的 $`A_2=\mu`$ 列为 **猜想 1**。

比利时巧克力问题还有额外的对称性和点位限制。Ji、Wang 和 Yu [9] 在[相关 Lean 项目](https://github.com/Jxxxx-2001/belgian-chocolate-lean)中给出了该问题的精确可镇定阈值。

## 主要结果

### 精确值与解析表达式

下确界可以取到。只需在一个固定区域上求解狄利克雷问题，将解在一点的值代入[精确公式](Goldberg.lean)，即可算出最小半径。

```math
A_2=\mu=\tan\!\left(\frac{\pi}{4}\bigl(1-U(\sqrt{2})\bigr)\right).
```

为定义 $`U`$，写 $`z=x+iy`$。从竖直开条带 $`0\lt x\lt 2`$ 中去掉以 $`[0,1]`$ 为直径的闭圆盘，得到区域 $`Q`$。换言之，区域内的点恰好满足以下两个条件。

```math
0\lt x\lt 2,\qquad x^2+y^2\gt x.
```

函数 $`U`$ 在 $`Q`$ 上调和，取值在 $`[0,1]`$ 内，并连续延拓到以下各段边界。

- 在虚轴 $`x=0`$ 上，除原点外，$`U=0`$。
- 在直线 $`x=2`$ 和圆周 $`x^2+y^2=x`$ 上，除原点外，$`U=1`$。

在原点和无穷远处不指定边界值。这些条件唯一确定了 $`Q`$ 上的 $`U`$。它在 $`\sqrt{2}`$ 处的值就是从该点观察时，直线和圆周这两段边界合在一起的调和测度。

通过条带上的泊松积分得到 $`U(\sqrt{2})\approx 0.9678066001412`$，代入公式得 $`A_2\approx 0.025290026766`$。这些小数是数值近似。Lean 证明了上述精确等式和[严格界](Goldberg/CandidateExistence.lean) $`0\lt A_2\lt 0.0253`$。

#### 调和测度的数值计算

记 $`P_g`$ 为条带上左边界取 0、右边界取 $`g`$ 的泊松积分。对 $`z=x+iy`$，令 $`s=\pi x/2`$ 和 $`v=\pi(y-t)/2`$，则

```math
P_g(z)=\int_{-\infty}^{\infty}\frac{g(t)\sin s}{4(\cosh v+\cos s)}\,dt.
```

映射 $`z\mapsto 2/z`$ 交换直线与圆周，并固定 $`\sqrt{2}`$。为使 $`P_g(z)+P_g(2/z)`$ 在这两段边界上都等于 1，从 $`g_0=1`$ 开始迭代

```math
g_{n+1}(y)=1-P_{g_n}\!\left(\frac{2}{2+iy}\right).
```

由于 $`P_1(z)=x/2`$，每次迭代后误差的一致范数至多为上一步的 $`1/2`$。取极限 $`g`$ 后，两项之和满足上述狄利克雷问题，因此 $`U(\sqrt{2})=2P_g(\sqrt{2})`$。上述近似值采用 60 次迭代，并在 $`[-28,28]`$ 上使用 1024 个节点的 Gauss–Legendre 求积。数值计算独立于 Lean 证明。

### 全部极值函数

函数 $`f`$ 属于 $`F_2`$ 且取到最小半径，当且仅当存在一个固定的复数 $`u`$，满足 $`|u|=1`$，使得 $`f`$ 在整个单位圆盘上具有以下两种形式之一。

```math
f(z)=h(uz),\quad f(z)=1-h(uz).
```

乘以 $`u`$ 表示旋转圆盘，用 $`1-h`$ 代替 $`h`$ 则交换了零点与 1 点。因此，每个极值函数只在两个不同的位置取到这两个值，其中一处为二重，另一处为一重。

### 两零点分离的定量下界与严格性

设 $`f`$ 在 $`\mathbb{D}`$ 上全纯，全部零点按重数列为 $`a,b`$，且唯一的 1 点为简单点。两个零点的伪双曲距离为

```math
\delta(a,b)=\left|\frac{a-b}{1-\overline{a}\,b}\right|.
```

此时半径满足定量下界

```math
\rho(f)\geq\mu+\frac{1}{25}\,\delta(a,b)^2.
```

当 $`a\ne b`$ 时，不等式**严格成立**。当 $`a=b`$ 时，距离为零，标准函数 $`h`$ 可以取到等号。对 $`1-f`$ 应用同一结论，就得到两个 1 点的分离估计。

## Lean 形式化

正文沿用 Bergweiler 和 Eremenko 的记号 $`\mu`$。Lean 中 `μ₂` 表示同一个常数，`μ` 用作可变的半径参数。[`candidateRadii_eq`](Goldberg/CandidateExistence.lean) 证明了候选半径集合只有一个元素。

使用 `import Goldberg` 即可导入[完整工程](Goldberg.lean)。下表中的声明均位于 `Goldberg` 命名空间。

| 数学内容 | Lean 声明 |
|---|---|
| 允许的函数类与半径 | [`Admissible`, `radius`, `A₂`](Goldberg/Basic.lean) |
| 覆盖与几何参数的唯一性 | [`Canonical`, `μ₂`](Goldberg/Cover.lean) · [`candidateRadii_eq`](Goldberg/CandidateExistence.lean) |
| 总命题与证明 | [`GoldbergConjecture`](Goldberg/Reduction.lean) · [`goldberg_second_constant`](Goldberg/SecondConstant.lean) |
| 调和测度公式 | [`Barrier.DirichletData`, `Barrier.DirichletData.unique_on_Q`, `A₂_harmonic_formula`](Goldberg.lean) |
| 精确值、等号情形与分离估计 | [`A₂_eq_μ₂`, `extremal_orbit`, `split_separation`](Goldberg/SecondConstant.lean) |
| 用导数计重数、用最大值定义半径的等价表述 | [`DefinitionReview.admissible_iff`](Goldberg/OriginalDefinition.lean) · [`DefinitionReview.geometric_minimum`, `DefinitionReview.original_extremals`](Goldberg/OriginalConclusion.lean) |

### 证明思路

1. [构造覆盖](Goldberg/CandidateExistence.lean)，证明居中归一化后的半径唯一，从而得到半径为 $`\mu`$ 的允许函数。
2. [约化重数](Goldberg/Profile.lean)。通过分析函数在外环域上的行为，证明当半径足够小时，必要时交换 0 与 1 后，按重数计只有两个零点和一个 1 点。
3. [比较零点分离与合并的情形](Goldberg/Coalescence.lean)。对扣除分离惩罚项后的半径求极小值，利用[局部全纯变分](Goldberg/SurgeryRealization.lean)排除两个零点相异的极小构型，再通过[等号条件](Goldberg/Reduction.lean)确定全部极值函数。

## 构建与复核

安装 [Elan](https://github.com/leanprover/elan) 后，在仓库根目录执行以下命令。[lean-toolchain](lean-toolchain) 指定 Lean 4.36.0-rc2，[lake-manifest.json](lake-manifest.json) 锁定依赖版本。

```sh
lake exe cache get
lake build Goldberg
lake env lean verification/Target.lean
lake env lean verification/AllAxioms.lean
```

第一条命令下载 Mathlib 缓存。[Target.lean](verification/Target.lean) 核对各定理的精确类型。[AllAxioms.lean](verification/AllAxioms.lean) 检查项目的全部 296 个模块，仅允许依赖 `propext`、`Classical.choice` 和 `Quot.sound` 三项公理。检查通过时，输出中会出现 `PASS modules=296`。

## 参考文献

### Goldberg 常数与极值问题

1. A. A. Goldberg, *On a theorem of Landau’s type*, Teor. Funktsiĭ Funkcional. Anal. i Priložen. **17** (1973), 200–206. MR0352464.
2. J. A. Jenkins, [*On a problem of A. A. Goldberg*](https://bc.umcs.pl/Content/31247/PDF/czas4050_36_37_1982_1983_9.pdf), Ann. Univ. Mariae Curie-Skłodowska Sect. A **36/37** (1982/83), 83–86.
3. V. D. Blondel, R. Rupp and H. S. Shapiro, [*On zero and one points of analytic functions*](https://publikationen.bibliothek.kit.edu/76795), Complex Variables **28** (1995), 189–192.
4. P. Batra, [*On Gol’dberg’s Constant A₂*](https://link.springer.com/article/10.1007/BF03321629), Comput. Methods Funct. Theory **7** (2007), 33–41.
5. W. Bergweiler and A. Eremenko, [*Gol’dberg’s constants*](https://link.springer.com/article/10.1007/s11854-013-0012-3), J. Anal. Math. **119** (2013), 365–402. [arXiv:1111.2296](https://arxiv.org/abs/1111.2296)
6. A. Eremenko, [*Goldberg’s constant and its relatives*](https://www.math.purdue.edu/~eremenko/dvi/goldconst.pdf), October 16, 2026.

### 同时镇定与相关研究

7. A. Eremenko, [*Simultaneous stabilization, avoidance and Goldberg’s constants*](https://arxiv.org/abs/1208.0778), arXiv:1208.0778 (2012), pp. 9–11.
8. W. Li, L. Wang and W. Yu, [*Some Open Problems on Simultaneous Stabilization of Linear Systems*](https://link.springer.com/article/10.1007/s11424-015-4182-1), J. Syst. Sci. Complex. **29** (2016), 289–299. 见式（5）和猜想 1。
9. X. Ji, L. Wang and W. Yu, [*The Exact Stabilizability Threshold for the Belgian Chocolate Problem*](https://arxiv.org/abs/2611.38786), arXiv:2611.38786 (2026). [Lean](https://github.com/Jxxxx-2001/belgian-chocolate-lean)

### 引用本项目

Xiang Ji，*The Second Goldberg Constant*，Lean 4 形式化证明。引用时请注明所用的 Git 提交哈希。[引用元数据](CITATION.cff)

## 许可与来源

本项目的原创 Lean 代码采用 [Apache License 2.0](LICENSE)。仓库根目录的两个 `FirstAnnulus*.lean` 文件和五个 `ModularLambda*.lean` 文件来自 [Belgian Chocolate](https://github.com/Jxxxx-2001/belgian-chocolate-lean) 项目，沿用同一许可。本项目的授权仅覆盖 Lean 源代码。各项依赖沿用各自的许可证。
