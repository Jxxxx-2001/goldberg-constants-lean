# The Second Goldberg Constant

**Xiang Ji**

Project affiliation: Intelligent Information Processing Laboratory, Beijing University of Posts and Telecommunications (北京邮电大学 智能信息处理实验室).

**Initial Lean formalization commit: 2026-12-21 · [ad7a781](https://github.com/Jxxxx-2001/goldberg-constants-lean/commit/ad7a781e7aaec5e9baef6fdea9ce0beb978dfbab).**

English · [中文](README.zh-CN.md) · [Main theorems](Goldberg/SecondConstant.lean) · [Statement checks](verification/Target.lean)

Let $`f`$ be holomorphic on the open unit disk. Its zeros satisfy $`f(z)=0`$ and its **1-points** satisfy $`f(z)=1`$. Suppose both counts, taken with multiplicity, are finite, positive and unequal. How small can a disk centered at the origin be if it must contain all these points?

This Lean 4 project proves that the minimum is $`A_2=\mu`$, numerically about $`0.025290026766`$. It classifies every function attaining the minimum and quantifies how much the radius increases when a double zero splits into two distinct zeros.

## Problem

### Definition of the second Goldberg constant

Let $`\mathbb{D}`$ be the open unit disk $`|z|\lt 1`$ in the complex plane. For a nonconstant holomorphic function $`f`$ on $`\mathbb{D}`$ and $`c`$ equal to 0 or 1, write $`Z_c(f)`$ for the set of points in $`\mathbb{D}`$ where $`f(z)=c`$. Their total multiplicity is

```math
N_c(f)=\sum_{a\in Z_c(f)} m_c(a).
```

Here $`m_c(a)`$ is the order of vanishing of $`f-c`$ at $`a`$, the first positive integer $`k`$ for which $`f^{(k)}(a)\ne 0`$. For example, a single double zero and a pair of simple zeros each give $`N_0(f)=2`$.

A function $`f`$ belongs to $`F_2`$ precisely when $`N_0(f)`$ and $`N_1(f)`$ are finite, positive and unequal. There are no restrictions on symmetry, boundedness or boundary values. For $`f\in F_2`$, let $`\rho(f)`$ be the radius of the smallest **closed disk centered at 0** containing both sets. The maximum exists because their union is finite and nonempty.

```math
\rho(f)=\max_{z\in Z_0(f)\cup Z_1(f)} |z|.
```

The **second Goldberg constant** is the infimum of these radii over all admissible functions.

```math
A_2=\inf_{f\in F_2}\rho(f).
```

Goldberg introduced the problem [1]. Jenkins studied the associated annulus estimates [2]. Blondel, Rupp and Shapiro [3] and Batra [4] obtained successive lower bounds for $`A_2`$.

### The Bergweiler–Eremenko conjecture

Bergweiler and Eremenko [5] defined $`\mu`$ independently of the minimization. Take the complex plane with 0 and 1 removed. Let $`A`$ and $`B`$ be the standard counterclockwise loops around 0 and 1, respectively. The connected covering associated with the subgroup $`\langle A^2,B\rangle`$ of the fundamental group can be written as

```math
h:\mathbb{D}\setminus\{-\mu,\mu\}\to\mathbb{C}\setminus\{0,1\}.
```

We place the two punctures symmetrically about 0 on the real axis, with $`0\lt\mu\lt 1`$. Filling them in extends $`h`$ holomorphically to the disk. Its only zero is a double zero at $`-\mu`$, and its only 1-point is a simple one at $`\mu`$.

Thus $`\rho(h)=\mu`$ gives the upper bound $`A_2\leq\mu`$. The conjecture asks whether **every** $`f\in F_2`$ satisfies $`\rho(f)\geq\mu`$, regardless of how many zeros and 1-points it has. Eremenko [6] also discusses the special case with total multiplicities 1 and 2 and the shape of its extremals.

### Connection with simultaneous stabilization

In control theory, simultaneous stabilization asks whether one controller can stabilize several systems. Eremenko [7] explains how this leads to prescribed zeros and 1-points. Li, Wang and Yu [8, pp. 293–294] give the bound $`t^\ast\geq A_2`$ for the discrete Belgian Chocolate threshold in equation (5) and list $`A_2=\mu`$ as **Conjecture 1**, crediting Bergweiler and Eremenko.

The Belgian Chocolate problem imposes additional symmetry and location constraints. Ji, Wang and Yu [9] determine its exact stabilizability threshold in a [related Lean project](https://github.com/Jxxxx-2001/belgian-chocolate-lean).

## Main results

### Exact value and analytic representation

The infimum is attained. To evaluate it, solve a Dirichlet problem on a fixed domain and substitute the solution at one point into the [exact formula](Goldberg.lean).

```math
A_2=\mu=\tan\!\left(\frac{\pi}{4}\bigl(1-U(\sqrt{2})\bigr)\right).
```

To define $`U`$, write $`z=x+iy`$. The domain $`Q`$ is the open vertical strip $`0\lt x\lt 2`$ with the closed disk of diameter $`[0,1]`$ removed. Equivalently, the two conditions for membership are

```math
0\lt x\lt 2,\qquad x^2+y^2\gt x.
```

The function $`U`$ is harmonic on $`Q`$, takes values in $`[0,1]`$ and extends continuously to the following boundary pieces.

- $`U=0`$ on the imaginary axis $`x=0`$, except at the origin.
- $`U=1`$ on the line $`x=2`$ and the circle $`x^2+y^2=x`$, except at the origin.

No value is prescribed at 0 or infinity. These data uniquely determine $`U`$ on $`Q`$. Its value at $`\sqrt{2}`$ is the harmonic measure of the line and circle together as seen from that point.

A strip Poisson integral gives $`U(\sqrt{2})\approx 0.9678066001412`$, hence $`A_2\approx 0.025290026766`$. The decimals are numerical estimates. Lean proves the exact identity above and the [strict bounds](Goldberg/CandidateExistence.lean) $`0\lt A_2\lt 0.0253`$.

#### Computing the harmonic measure

Let $`P_g`$ be the Poisson integral on the strip with left boundary value 0 and right boundary value $`g`$. For $`z=x+iy`$, set $`s=\pi x/2`$ and $`v=\pi(y-t)/2`$. Then

```math
P_g(z)=\int_{-\infty}^{\infty}\frac{g(t)\sin s}{4(\cosh v+\cos s)}\,dt.
```

The map $`z\mapsto 2/z`$ exchanges the line and circle and fixes $`\sqrt{2}`$. To make $`P_g(z)+P_g(2/z)`$ equal to 1 on both, start with $`g_0=1`$ and iterate

```math
g_{n+1}(y)=1-P_{g_n}\!\left(\frac{2}{2+iy}\right).
```

Since $`P_1(z)=x/2`$, this iteration contracts the uniform norm of the error by a factor of at most $`1/2`$. At the limit $`g`$, the sum solves the Dirichlet problem, so $`U(\sqrt{2})=2P_g(\sqrt{2})`$. The estimates above use 60 iterations and Gauss–Legendre quadrature on $`[-28,28]`$ with 1,024 nodes. This numerical calculation is separate from the Lean proof.

### All extremal functions

A function $`f`$ belongs to $`F_2`$ and attains the minimum if and only if $`f`$ has one of the following forms on the entire disk for a fixed complex number $`u`$ with $`|u|=1`$.

```math
f(z)=h(uz),\quad f(z)=1-h(uz).
```

Multiplication by $`u`$ rotates the disk. Replacing $`h`$ by $`1-h`$ exchanges the zeros and 1-points. In particular, every extremal takes the two values at just two distinct locations, one of multiplicity two and the other of multiplicity one.

### Quantitative separation of two zeros

Suppose $`f`$ is holomorphic on $`\mathbb{D}`$, has exactly two zeros $`a,b`$ counted with multiplicity, and has just one simple 1-point. The pseudohyperbolic distance between the zeros is

```math
\delta(a,b)=\left|\frac{a-b}{1-\overline{a}\,b}\right|.
```

The radius satisfies the quantitative lower bound

```math
\rho(f)\geq\mu+\frac{1}{25}\,\delta(a,b)^2.
```

The inequality is **strict** whenever $`a\ne b`$. When $`a=b`$, the distance vanishes and the canonical function $`h`$ attains equality. Applying the bound to $`1-f`$ gives the corresponding estimate for two 1-points.

## Lean formalization

We follow Bergweiler and Eremenko in writing $`\mu`$. In Lean, `μ₂` names this same constant, while `μ` is a variable ranging over possible radii. The theorem [`candidateRadii_eq`](Goldberg/CandidateExistence.lean) proves that the set of candidate radii is a singleton.

[Import the full project](Goldberg.lean) with `import Goldberg`. The declarations below are in the `Goldberg` namespace.

| Mathematical content | Lean declarations |
|---|---|
| Admissible functions and radius | [`Admissible`, `radius`, `A₂`](Goldberg/Basic.lean) |
| Covering and uniqueness of its parameter | [`Canonical`, `μ₂`](Goldberg/Cover.lean) · [`candidateRadii_eq`](Goldberg/CandidateExistence.lean) |
| Combined statement and proof | [`GoldbergConjecture`](Goldberg/Reduction.lean) · [`goldberg_second_constant`](Goldberg/SecondConstant.lean) |
| Harmonic measure formula | [`Barrier.DirichletData`, `Barrier.DirichletData.unique_on_Q`, `A₂_harmonic_formula`](Goldberg.lean) |
| Exact value, equality cases and separation | [`A₂_eq_μ₂`, `extremal_orbit`, `split_separation`](Goldberg/SecondConstant.lean) |
| Equivalent formulation using derivatives and a maximum | [`DefinitionReview.admissible_iff`](Goldberg/OriginalDefinition.lean) · [`DefinitionReview.geometric_minimum`, `DefinitionReview.original_extremals`](Goldberg/OriginalConclusion.lean) |

### Proof outline

1. [Construct the covering](Goldberg/CandidateExistence.lean) and show that its centered radius is unique. This gives an admissible function of radius $`\mu`$.
2. [Reduce the multiplicities](Goldberg/Profile.lean) by studying the map on an outer annulus. For sufficiently small radii, the only possibility up to exchanging 0 and 1 is two zeros and one 1-point, counted with multiplicity.
3. [Compare separated and coalescing zeros](Goldberg/Coalescence.lean). A [local holomorphic variation](Goldberg/SurgeryRealization.lean) rules out a minimizing configuration with distinct zeros for the penalized radius. The [equality argument](Goldberg/Reduction.lean) then identifies every extremal function.

## Verification

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root. [lean-toolchain](lean-toolchain) selects Lean 4.36.0-rc2 and [lake-manifest.json](lake-manifest.json) pins the dependencies.

```sh
lake exe cache get
lake build Goldberg
lake env lean verification/Target.lean
lake env lean verification/AllAxioms.lean
```

The first command downloads the Mathlib cache. [Target.lean](verification/Target.lean) checks the exact theorem types. [AllAxioms.lean](verification/AllAxioms.lean) checks all 296 project modules and allows only `propext`, `Classical.choice` and `Quot.sound`. Look for `PASS modules=296` in its output.

## References

### Goldberg’s constants and extremal problems

1. A. A. Goldberg, *On a theorem of Landau’s type*, Teor. Funktsiĭ Funkcional. Anal. i Priložen. **17** (1973), 200–206. MR0352464.
2. J. A. Jenkins, [*On a problem of A. A. Goldberg*](https://bc.umcs.pl/Content/31247/PDF/czas4050_36_37_1982_1983_9.pdf), Ann. Univ. Mariae Curie-Skłodowska Sect. A **36/37** (1982/83), 83–86.
3. V. D. Blondel, R. Rupp and H. S. Shapiro, [*On zero and one points of analytic functions*](https://publikationen.bibliothek.kit.edu/76795), Complex Variables **28** (1995), 189–192.
4. P. Batra, [*On Gol’dberg’s Constant A₂*](https://link.springer.com/article/10.1007/BF03321629), Comput. Methods Funct. Theory **7** (2007), 33–41.
5. W. Bergweiler and A. Eremenko, [*Gol’dberg’s constants*](https://link.springer.com/article/10.1007/s11854-013-0012-3), J. Anal. Math. **119** (2013), 365–402. [arXiv:1111.2296](https://arxiv.org/abs/1111.2296)
6. A. Eremenko, [*Goldberg’s constant and its relatives*](https://www.math.purdue.edu/~eremenko/dvi/goldconst.pdf), October 16, 2026.

### Simultaneous stabilization and related work

7. A. Eremenko, [*Simultaneous stabilization, avoidance and Goldberg’s constants*](https://arxiv.org/abs/1208.0778), arXiv:1208.0778 (2012), pp. 9–11.
8. W. Li, L. Wang and W. Yu, [*Some Open Problems on Simultaneous Stabilization of Linear Systems*](https://link.springer.com/article/10.1007/s11424-015-4182-1), J. Syst. Sci. Complex. **29** (2016), 289–299. See equation (5) and Conjecture 1.
9. X. Ji, L. Wang and W. Yu, [*The Exact Stabilizability Threshold for the Belgian Chocolate Problem*](https://arxiv.org/abs/2611.38786), arXiv:2611.38786 (2026). [Lean](https://github.com/Jxxxx-2001/belgian-chocolate-lean)

### Citing this formalization

Xiang Ji, *The Second Goldberg Constant*, Lean 4 formalization. Please include the Git commit you used. [Citation metadata](CITATION.cff)

## License and attribution

The original Lean code in this project is licensed under the [Apache License 2.0](LICENSE). The two `FirstAnnulus*.lean` and five `ModularLambda*.lean` files in the repository root come from the [Belgian Chocolate](https://github.com/Jxxxx-2001/belgian-chocolate-lean) project and retain the same license. This grant covers Lean source code only. Dependencies retain their respective licenses.
