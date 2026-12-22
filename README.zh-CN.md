# Goldberg 第二常数及其极值函数

[English](README.md) · [定理 1.1](Goldberg/MainTheorem.lean) · [证明库](Goldberg.lean) · [核验脚本](verification/Check.lean)

设单位圆盘内全纯函数的零点和 1 点按重数计均为有限个，两个总重数均为正且互不相等。以原点为心、包含所有这些点的闭圆盘半径最小是多少？这个最小半径就是 Goldberg 第二常数 A₂。

## 主定理

本工程用 Lean 4 证明了 Bergweiler 与 Eremenko 的猜想，并给出了全部极值函数。

```math
A_2 = \mu = \tan\!\left(\frac{\pi}{4}\bigl(1-U(\sqrt{2})\bigr)\right).
```

从条带 0 < Re z < 2 中去掉以 [0, 1] 为直径的闭圆盘。上式中的 U 是所得区域上的调和测度，在圆周和右边界上取值为 1，在虚轴上取值为 0。数值近似 A₂ ≈ 0.02529002677 仅供参考，形式化证明使用精确公式。

除旋转及交换 0 与 1 外，唯一的极值函数是填孔后的规范化覆盖。它在 −μ 处有一个二重零点，在 μ 处有一个简单 1 点。

## 从复分析到同时镇定

对于一个简单零点和两个按重数计的 1 点，实对称性不改变最小半径。[比利时巧克力问题](https://github.com/Jxxxx-2001/belgian-chocolate-lean)规定了插值节点 0 和 ±it，使两个 1 点无法重合。由此得到与临界圆盘参数的严格比较 **A₂ < t<sub>∗</sub>**。

## 论文与 Lean 证明

* [定理 1.1](Goldberg/MainTheorem.lean) 的入口为 `Goldberg.main_theorem`。它证明最小值、调和测度公式及极值函数的充要条件。[论文定义](Goldberg/Definitions/OriginalDefinition.lean)按首个非零导数计算重数，[基础定义](Goldberg/Definitions/Basic.lean)用多重集记录零点和 1 点。函数相等只在单位开圆盘内要求。
* [推论 2.1](Goldberg/Corollaries/Centers.lean) 的入口为 `Goldberg.corollary_2_1`。对一个单零点和按重数计两个 1 点的函数，先对中心取最小值，再对函数取最小值。双曲半径采用 `2 * Real.artanh r`，等于 log((1+r)/(1−r))。圆盘自同构用圆盘内的中心和单位复数参数表示。
* [推论 2.2](Goldberg/Corollaries/RealSym.lean) 的入口为 `Goldberg.corollary_2_2`。它证明实对称条件下最小值不变，并在中心为原点时给出两种极值函数。反射保留解析重数。把一对共轭标记点的距离不等式相加即可得到实最优中心。
* [推论 2.3](Goldberg/Corollaries/ChocolateCor.lean) 的入口为 `Goldberg.corollary_2_3`。由平衡割缝的调和测度公式定义 `tStar`，再由 `disk_threshold` 证明圆盘可行区间和左端点的可达性。若 A₂ 等于该端点，两个互异的 1 点必须重合，因而 A₂ 严格小于该端点。[Chocolate](Goldberg/Chocolate) 收录这一比较所需的圆盘定理证明。[Shared](Goldberg/Shared) 存放两个问题共用的模函数和环域论证。

## 主证明路线

主定理直接采用论文中的[有界 Dirichlet 问题](Goldberg/Covering/BoundedDirichlet.lean)，以直角坐标给出区域及边界条件。仅要求调和函数在开区域内有某个有限界，无需预设其值在 [0,1] 内。证明在整个区域内给出唯一性，且不对原点或无穷远处指定边值。

[星形割线能量估计](Goldberg/StarEnergy/StarEnergy.lean)排除绝对迹 14。[极小值证明](Goldberg/Minimization/DirectMinimum.lean)直接对原半径作变分，对应 κ = 0。覆盖构造与 [Dirichlet 边值数据](Goldberg/Covering/Dirichlet.lean)给出调和测度公式。可单独执行 `lake build Goldberg.MainTheorem` 检查主定理。主定理的证明独立于比利时巧克力圆盘阈值。

本工程不收录定量稳定性定理和常数的小数近似计算。代码从 Goldberg 常数和比利时巧克力问题的原形式化工程整理而来，沿用 [Apache 2.0 许可](LICENSE)。

## 独立编译和核验

在本目录下使用 `lean-toolchain` 指定的 Lean 4.36.0-rc2，并保留锁定版本的 `lake-manifest.json`。依次执行

```sh
lake exe cache get
lake build Goldberg
lake env lean verification/Check.lean
```

第一条命令下载 Mathlib 缓存。内存紧张时可先将环境变量 `LEAN_NUM_THREADS` 设为 2。最后一条命令核对四项结论的类型，分别追踪实际调用的本地证明，打印公理依赖，并检查全部项目声明。允许的三项标准公理为 `propext`、`Classical.choice`、`Quot.sound`。

直接依赖为 [Mathlib](https://github.com/leanprover-community/mathlib4) 和 [TauCeti](https://github.com/TauCetiProject/TauCeti)，版本由清单锁定。

## 本版核验结果

证明库共 321 个 Lean 文件、38,791 行，另有 1 个 171 行的核验脚本。下列前四行是从各定理的类型和证明项实际追溯到的本地依赖，彼此重叠。最后一行包括整个证明库的定义、引理、定理及 Lean 自动生成的声明。

```text
PASS Goldberg.main_theorem (291 local modules, 3105 local declarations)
PASS Goldberg.corollary_2_1 (288 local modules, 3109 local declarations)
PASS Goldberg.corollary_2_2 (289 local modules, 3125 local declarations)
PASS Goldberg.corollary_2_3 (269 local modules, 4297 local declarations)
PASS axiom check (321 local modules, 5969 declarations)
```

首次 Lean 形式化提交 · 2026-12-21 · [ad7a781](https://github.com/Jxxxx-2001/goldberg-constants-lean/commit/ad7a781e7aaec5e9baef6fdea9ce0beb978dfbab)
