# The Second Goldberg Constant and Its Extremal Functions

[中文](README.zh-CN.md) · [Theorem 1.1](Goldberg/MainTheorem.lean) · [Proof library](Goldberg.lean) · [Verification](verification/Check.lean)

How small a closed disk centered at the origin can contain every zero and every 1-point of a holomorphic function on the unit disk? Suppose both counts, with multiplicity, are finite, positive and unequal. The least possible radius is the second Goldberg constant A₂.

## The main theorem

This Lean 4 formalization proves the conjecture of Bergweiler and Eremenko and classifies all extremal functions.

```math
A_2 = \mu = \tan\!\left(\frac{\pi}{4}\bigl(1-U(\sqrt{2})\bigr)\right).
```

Here U is harmonic measure in the strip 0 < Re z < 2 with the closed disk of diameter [0, 1] removed. It has boundary value 1 on the circle and the right edge, and 0 on the imaginary axis. The numerical value A₂ ≈ 0.02529002677 is included for orientation. The formal proof uses the exact formula.

Up to rotation and interchange of 0 and 1, the unique extremal is the normalized covering with its punctures filled in. It has a double zero at −μ and a simple 1-point at μ.

## From complex analysis to simultaneous stabilization

For one simple zero and two 1-points counted with multiplicity, real symmetry leaves the minimum unchanged. In the [Belgian chocolate problem](https://github.com/Jxxxx-2001/belgian-chocolate-lean), the prescribed nodes 0 and ±it keep the two 1-points distinct. This gives the strict comparison **A₂ < t<sub>∗</sub>** with the critical disk parameter.

## Paper and Lean proofs

* [Theorem 1.1](Goldberg/MainTheorem.lean) — `Goldberg.main_theorem` proves the minimum, the Dirichlet formula and both directions of the equality classification. The [paper definition](Goldberg/Definitions/OriginalDefinition.lean) uses the first nonzero derivative for multiplicity. [Basic definitions](Goldberg/Definitions/Basic.lean) encode the divisors by multisets. Equality of functions is required only on the open disk.
* [Corollary 2.1](Goldberg/Corollaries/Centers.lean) — `Goldberg.corollary_2_1` minimizes first over centers and then over functions with a simple zero and two one-points counted with multiplicity. The radius conversion is `2 * Real.artanh r`, equal to log((1+r)/(1−r)). The automorphisms are parameterized by a center in the disk and a unit complex multiplier.
* [Corollary 2.2](Goldberg/Corollaries/RealSym.lean) — `Goldberg.corollary_2_2` proves the same minimum for real-symmetric functions and classifies the centered extremals. Reflection preserves orders. A real minimizing center follows by adding the two distance inequalities for conjugate marks.
* [Corollary 2.3](Goldberg/Corollaries/ChocolateCor.lean) — `Goldberg.corollary_2_3` proves the strict inequality A₂ < t<sub>∗</sub>. The balanced-slit formula defines `tStar`. The proof of `disk_threshold` identifies the feasible interval and supplies its left endpoint. Equality would merge the two distinct one-points. [Chocolate](Goldberg/Chocolate) supplies the disk theorem used here. [Shared](Goldberg/Shared) contains modular and annular arguments common to the two problems.

## Main proof

The [bounded Dirichlet problem](Goldberg/Covering/BoundedDirichlet.lean) uses the Cartesian domain and the boundary values of Theorem 1.1. It requires only a finite bound on the open domain. The proof establishes uniqueness there without imposing values at zero or infinity.

The [star-slit energy estimate](Goldberg/StarEnergy/StarEnergy.lean) excludes absolute trace 14. The [minimum proof](Goldberg/Minimization/DirectMinimum.lean) uses the variation of the original radius, with the separation penalty absent (κ = 0). The analytic construction and the [Dirichlet data](Goldberg/Covering/Dirichlet.lean) give the harmonic formula. To check just the main theorem run `lake build Goldberg.MainTheorem`. Its proof does not require the Belgian chocolate disk threshold.

The numerical approximation to the constant and the quantitative stability theorem are outside this package. The code adapts the Goldberg and Belgian chocolate formalizations under the [Apache 2.0 license](LICENSE).

## Reproduce the checks

Use Lean 4.36.0-rc2 as selected by `lean-toolchain`. From this directory run

```sh
lake exe cache get
lake build Goldberg
lake env lean verification/Check.lean
```

Keep the supplied manifest for the pinned revisions. The first command downloads the Mathlib cache. On machines with limited memory, set `LEAN_NUM_THREADS` to 2 before building. The checks print the axioms of the four results, verify their types, inspect the actual local proof dependencies of each result, and check all imported project declarations against the list `propext`, `Classical.choice`, `Quot.sound`.

The project uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). The manifest pins both revisions.

## Verification results for this version

The library has 321 Lean files and 38,791 lines, plus a separate 171-line verification script. The first four counts trace the declarations needed by each statement and proof. These sets overlap. The last line covers the entire library, including definitions and automatically generated declarations.

```text
PASS Goldberg.main_theorem (291 local modules, 3105 local declarations)
PASS Goldberg.corollary_2_1 (288 local modules, 3109 local declarations)
PASS Goldberg.corollary_2_2 (289 local modules, 3125 local declarations)
PASS Goldberg.corollary_2_3 (269 local modules, 4297 local declarations)
PASS axiom check (321 local modules, 5969 declarations)
```

Initial Lean formalization · 2026-12-21 · [ad7a781](https://github.com/Jxxxx-2001/goldberg-constants-lean/commit/ad7a781e7aaec5e9baef6fdea9ce0beb978dfbab)
