# The Second Goldberg Constant

**Xiang Ji**

English · [中文](README.zh-CN.md) · [Main theorems](Goldberg/SecondConstant.lean) · [Statement checks](verification/Target.lean)

How small a disk centered at the origin can contain every zero and every $1$-point of a holomorphic function when their total multiplicities differ? This Lean 4 formalization proves the Bergweiler–Eremenko conjecture $A_2=\mu$, classifies all extremal functions and quantifies the cost of separating two zeros.

## Problem

Let $\mathbb D$ be the open unit disk. Let $F_2$ consist of holomorphic functions $f$ on $\mathbb D$ for which the numbers of zeros and $1$-points, counted with multiplicity, are finite, positive and distinct. Define

$$
\rho(f)=\max\bigl\{|z|:z\in\mathbb D,\ f(z)\in\{0,1\}\bigr\},
\qquad A_2=\inf_{f\in F_2}\rho(f).
$$

Bergweiler and Eremenko defined a candidate using a covering of $\mathbb C\setminus\{0,1\}$. Write $A,B$ for the positive generators around $0,1$, respectively. The covering associated with $\langle A^2,B\rangle$ extends to a holomorphic function $h$ on $\mathbb D$ with a double zero at $-\mu$ and a simple $1$-point at $\mu$. These are its only preimages of $0$ and $1$. The formalization writes $\mu_2$ for this geometric parameter.

## Main Results

**Exact value.** The infimum is attained, and

$$
\boxed{A_2=\mu_2}, \qquad 0<\mu_2<0.0253.
$$

**All extremal functions.** A function $f$ belongs to $F_2$ and attains the minimum if and only if, for some $|u|=1$, one of the following identities holds throughout $\mathbb D$.

$$
f(z)=h(uz) \qquad\text{or}\qquad f(z)=1-h(uz).
$$

**Separation of two zeros.** Let $f$ be holomorphic on $\mathbb D$ with exactly two zeros $a,b$ counted with multiplicity and just one simple $1$-point. Then

$$
\rho(f)\geq \mu_2+\frac{1}{25}\left|\frac{a-b}{1-\overline a b}\right|^2.
$$

The inequality is strict when $a\ne b$. Applying the same result to $1-f$ exchanges the roles of the two values.

## Formalization

[Import the full project](Goldberg.lean) with `import Goldberg`. The declarations below are in the `Goldberg` namespace.

| Mathematical content | Lean declarations |
|---|---|
| Admissible functions and radius | [`Admissible`, `radius`, `A₂`](Goldberg/Basic.lean) |
| Covering and uniqueness of its parameter | [`Canonical`, `μ₂`](Goldberg/Cover.lean) · [`candidateRadii_eq`](Goldberg/CandidateExistence.lean) |
| Combined statement and proof | [`GoldbergConjecture`](Goldberg/Reduction.lean) · [`goldberg_second_constant`](Goldberg/SecondConstant.lean) |
| Exact value, equality cases and separation | [`A₂_eq_μ₂`, `extremal_orbit`, `split_separation`](Goldberg/SecondConstant.lean) |
| Equivalent formulation using derivatives and a maximum | [`DefinitionReview.admissible_iff`](Goldberg/OriginalDefinition.lean) · [`DefinitionReview.geometric_minimum`, `DefinitionReview.original_extremals`](Goldberg/OriginalConclusion.lean) |

### Proof outline

1. [Construct the covering](Goldberg/CandidateExistence.lean) and show that its centered radius is unique. This gives an admissible function of radius $\mu_2$.
2. [Reduce the multiplicities](Goldberg/Profile.lean) by studying the map on an outer annulus. For sufficiently small radii, the only possibility up to exchanging $0$ and $1$ is two zeros and one $1$-point, counted with multiplicity.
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

1. A. A. Goldberg, *On a theorem of Landau’s type*, Teor. Funktsiĭ Funkcional. Anal. i Priložen. **17** (1973), 200–206.
2. J. A. Jenkins, *On a problem of A. A. Goldberg*, Ann. Univ. Mariae Curie-Skłodowska Sect. A **36/37** (1982/83), 83–86.
3. W. Bergweiler and A. Eremenko, [*Goldberg’s constants*](https://doi.org/10.1007/s11854-013-0012-3), J. Anal. Math. **119** (2013), 365–402. [arXiv:1111.2296](https://arxiv.org/abs/1111.2296)

### Citing this formalization

Xiang Ji, *The Second Goldberg Constant*, Lean 4 formalization. Please include the Git commit you used. [Citation metadata](CITATION.cff)

## License

The original Lean code in this project is licensed under the [Apache License 2.0](LICENSE). The two `FirstAnnulus*.lean` and five `ModularLambda*.lean` files in the repository root come from the [Belgian Chocolate](https://github.com/Jxxxx-2001/belgian-chocolate-lean) project and retain the same license. This grant covers Lean source code only. Dependencies retain their respective licenses.
