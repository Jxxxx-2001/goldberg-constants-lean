# Goldberg 第二常数

**Xiang Ji**

[English](README.md) · 中文 · [主要定理](Goldberg/SecondConstant.lean) · [命题核对](verification/Target.lean)

在单位圆盘内，一个全纯函数的零点和 $`1`$ 点的总重数均为正且彼此不同时，以原点为圆心、包含所有这些点的圆盘半径最小是多少？本项目用 Lean 4 证明了 Bergweiler–Eremenko 猜想 $`A_2=\mu`$，给出了全部极值函数，并估计了两个零点分离时半径的增量。

## 数学问题

记 $`\mathbb{D}`$ 为开单位圆盘。设 $`F_2`$ 为 $`\mathbb{D}`$ 上全纯、零点和 $`1`$ 点的总重数均为有限正整数且彼此不同的函数所成的类。定义

```math
\rho(f)=\max\bigl\lbrace |z| : z\in\mathbb{D},\ f(z)\in\lbrace 0,1\rbrace \bigr\rbrace,
\qquad A_2=\inf_{f\in F_2}\rho(f).
```

Bergweiler 和 Eremenko 通过 $`\mathbb{C}\setminus\lbrace 0,1\rbrace`$ 的覆盖定义了 $`\mu`$。记 $`A,B`$ 分别为绕 $`0,1`$ 正向一周的标准生成元。与子群 $`\langle A^2,B\rangle`$ 对应的覆盖可延拓为 $`\mathbb{D}`$ 上的全纯函数 $`h`$。它的唯一零点是 $`-\mu`$ 处的二重零点，唯一的 $`1`$ 点是 $`\mu`$ 处的简单 $`1`$ 点。

## 主要结果

### 精确值

下确界可以取到。计算这个值时，可以直接求解一个固定区域上的狄利克雷问题，无须再对 $`F_2`$ 中的函数求下确界。令

```math
Q=\left\lbrace z\in\mathbb{C} : 0\lt\operatorname{Re}z\lt 2,\quad 0\lt\operatorname{Re}(2/z)\lt 2 \right\rbrace.
```

设 $`U`$ 是 $`Q`$ 上的有界调和函数，在虚轴上的边界值为 $`0`$，在直线 $`\operatorname{Re}z=2`$ 和圆周 $`|z-1/2|=1/2`$ 上的边界值均为 $`1`$。在 $`0`$ 和 $`\infty`$ 处不指定边界值。则

```math
\boxed{A_2=\mu=\tan\left(\frac{\pi}{4}\left(1-U(\sqrt{2})\right)\right)}.
```

其中 $`U(\sqrt{2})`$ 是从 $`\sqrt{2}`$ 观察时，直线和圆周这两段边界合在一起的调和测度。[Lean 证明](Goldberg.lean)给出了解的存在性、在 $`Q`$ 内的唯一性和上述精确公式。用条带上的泊松积分数值计算得到 $`A_2\approx 0.025290026766`$。该小数是近似值，Lean 证明的严格界为 $`0\lt A_2\lt 0.0253`$。

### 全部极值函数

函数 $`f`$ 属于 $`F_2`$ 且取到最小半径，当且仅当存在满足 $`|u|=1`$ 的复数 $`u`$，使下列两个等式之一在整个 $`\mathbb{D}`$ 上成立。

```math
f(z)=h(uz) \qquad\text{或}\qquad f(z)=1-h(uz).
```

### 两个零点的分离估计

设 $`f`$ 在 $`\mathbb{D}`$ 上全纯，全部零点按重数列为 $`a,b`$，且只有一个 $`1`$ 点，其重数为 $`1`$。则

```math
\rho(f)\geq \mu+\frac{1}{25}\left|\frac{a-b}{1-\overline{a}\,b}\right|^2.
```

当 $`a\ne b`$ 时，不等式严格成立。对 $`1-f`$ 应用同一结论，即可得到交换零点与 $`1`$ 点后的估计。

## Lean 形式化

正文沿用 Bergweiler 和 Eremenko 的记号 $`\mu`$。Lean 中 `μ₂` 表示同一个常数，`μ` 用作可变的半径参数。[`candidateRadii_eq`](Goldberg/CandidateExistence.lean) 证明了候选半径集合只有一个元素。

使用 `import Goldberg` 即可导入[完整工程](Goldberg.lean)。下表中的声明均位于 `Goldberg` 命名空间。

| 数学内容 | Lean 声明 |
|---|---|
| 允许的函数类与半径 | [`Admissible`, `radius`, `A₂`](Goldberg/Basic.lean) |
| 覆盖与几何参数的唯一性 | [`Canonical`, `μ₂`](Goldberg/Cover.lean) · [`candidateRadii_eq`](Goldberg/CandidateExistence.lean) |
| 总命题与证明 | [`GoldbergConjecture`](Goldberg/Reduction.lean) · [`goldberg_second_constant`](Goldberg/SecondConstant.lean) |
| 调和测度公式 | [`A₂_harmonic_formula`](Goldberg.lean) |
| 精确值、等号情形与分离估计 | [`A₂_eq_μ₂`, `extremal_orbit`, `split_separation`](Goldberg/SecondConstant.lean) |
| 用导数计重数、用最大值定义半径的等价表述 | [`DefinitionReview.admissible_iff`](Goldberg/OriginalDefinition.lean) · [`DefinitionReview.geometric_minimum`, `DefinitionReview.original_extremals`](Goldberg/OriginalConclusion.lean) |

### 证明思路

1. [构造覆盖](Goldberg/CandidateExistence.lean)，证明居中归一化后的半径唯一，从而得到半径为 $`\mu`$ 的允许函数。
2. [约化重数](Goldberg/Profile.lean)。通过分析函数在外环域上的行为，证明当半径足够小时，必要时交换 $`0`$ 与 $`1`$ 后，按重数计只有两个零点和一个 $`1`$ 点。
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

1. A. A. Goldberg, *On a theorem of Landau’s type*, Teor. Funktsiĭ Funkcional. Anal. i Priložen. **17** (1973), 200–206.
2. J. A. Jenkins, *On a problem of A. A. Goldberg*, Ann. Univ. Mariae Curie-Skłodowska Sect. A **36/37** (1982/83), 83–86.
3. W. Bergweiler and A. Eremenko, [*Goldberg’s constants*](https://doi.org/10.1007/s11854-013-0012-3), J. Anal. Math. **119** (2013), 365–402. [arXiv:1111.2296](https://arxiv.org/abs/1111.2296)

### 引用本项目

Xiang Ji，*The Second Goldberg Constant*，Lean 4 形式化证明。引用时请注明所用的 Git 提交哈希。[引用元数据](CITATION.cff)

## 许可与来源

本项目的原创 Lean 代码采用 [Apache License 2.0](LICENSE)。仓库根目录的两个 `FirstAnnulus*.lean` 文件和五个 `ModularLambda*.lean` 文件来自 [Belgian Chocolate](https://github.com/Jxxxx-2001/belgian-chocolate-lean) 项目，沿用同一许可。本项目的授权仅覆盖 Lean 源代码。各项依赖沿用各自的许可证。
