import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Asymptotics
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Goldberg.Surgery

/-! The real analytic implicit equation for the seam and marked points.
We restrict the two parameters to e = K t² before solving the equation. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic remainder of a real analytic curve in a normed space. -/
theorem quadratic {v : ℝ → E} {d : E} (h : AnalyticAt ℝ v 0) (hd : HasDerivAt v d 0) :
    (fun t : ℝ => v t - v 0 - t • d) =O[𝓝 0] (fun t => t ^ 2) := by
  obtain ⟨p, hp⟩ := h
  have h1 (t : ℝ) : p 1 (fun _ => t) = t • d := by
    rw [← hp.hasFDerivAt.hasDerivAt.unique hd, ← map_smul, smul_eq_mul, mul_one]
    rfl
  have h2 (t : ℝ) : p.partialSum 2 t = v 0 + t • d := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, hp.coeff_zero, h1]
  simpa [h2, ← sub_add_eq_sub_sub, Real.norm_eq_abs, sq_abs] using
    hp.isBigO_sub_partialSum_pow 2

/-- Quantitative smallness with a single spare unit in the coefficient. -/
theorem linear_bound {v : ℝ → E} {d : E} (h0 : v 0 = 0) (hd : HasDerivAt v d 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖v t‖ ≤ (‖d‖ + 1) * |t| := by
  have h := (hasDerivAt_iff_isLittleO.mp hd).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h] with t ht
  simp [h0, Real.norm_eq_abs] at ht
  calc
    _ ≤ ‖v t - t • d‖ + ‖t • d‖ := norm_le_norm_sub_add _ _
    _ ≤ |t| + ‖t • d‖ := add_le_add_left ht _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs]; ring

/-- Derivative of an equation whose vertical derivative is the identity. -/
def jac (q : E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight q + ContinuousLinearMap.snd ℝ ℝ E

@[simp] theorem jac_apply (q : E) (x : ℝ × E) : jac q x = x.1 • q + x.2 := rfl



/-- Solve at an arbitrary base point, keeping local uniqueness and the velocity. -/
theorem solve [CompleteSpace E] {F : ℝ × E → E} {p q : E}
    (ha : AnalyticAt ℝ F (0, p)) (hd : HasFDerivAt F (jac q) (0, p)) :
    ∃ v : ℝ → E, v 0 = p ∧ AnalyticAt ℝ v 0 ∧ HasDerivAt v (-q) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), F (t, v t) = F (0, p)) ∧
      ∀ᶠ x in 𝓝 ((0 : ℝ), p), F x = F (0, p) ↔ v x.1 = x.2 := by
  have hc : ContDiffAt ℝ ω F (0, p) := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have he : fderiv ℝ F (0, p) ∘L .inr ℝ ℝ E = .id ℝ E := by
    ext w
    simp [hd.fderiv]
  have hi : (fderiv ℝ F (0, p) ∘L .inr ℝ ℝ E).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_,
    hc.eventually_apply_implicitFunction hn hi, hc.eventually_apply_eq_iff_implicitFunction hn hi⟩
  have h := (hc.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt.hasDerivAt
  rw [he, ContinuousLinearMap.inverse_id] at h
  simpa [hd.fderiv] using h


/-- Seam trace on either side, with K fixed before applying the implicit theorem. -/
def traceMap (K : ℝ) (z B : E) (L : E →L[ℝ] E) (x : ℝ × E) : E :=
  (1 - K * x.1 ^ 2) • z + x.1 • B + L x.2

@[simp] theorem traceMap_zero (K : ℝ) (z B : E) (L : E →L[ℝ] E) :
    traceMap K z B L (0, 0) = z := by simp [traceMap]

theorem traceMap_analytic (K : ℝ) (z B : E) (L : E →L[ℝ] E) :
    AnalyticAt ℝ (traceMap K z B L) (0, 0) := by
  apply ContDiffAt.analyticAt
  unfold traceMap
  fun_prop

theorem traceMap_deriv (K : ℝ) (z B : E) (L : E →L[ℝ] E) :
    HasFDerivAt (traceMap K z B L)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight B + L.comp (.snd ℝ ℝ E)) (0, 0) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E)))
  have hc := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ((0 : ℝ), (0 : E))
  have he := (hc.sub ((ht.mul ht).const_mul K)).smul_const z
  have ho := (he.add (ht.smul_const B)).add
    (L.hasFDerivAt.comp ((0 : ℝ), (0 : E)) hasFDerivAt_snd)
  convert! ho using 1
  · ext x
    simp [traceMap, pow_two]
  · apply ContinuousLinearMap.ext
    intro x
    simp

/-- F and G are substitution operators, already multiplied by the fixed inverse of
the unperturbed derivative. Thus DF at z is the identity. -/
def seam (K : ℝ) (z B : E) (I O : E →L[ℝ] E) (F G : E → E) (x : ℝ × E) : E :=
  F (traceMap K z B I x) + x.1 • G (traceMap K z B I x) - F (traceMap K z B O x)

theorem seam_analytic {z : E} {F G : E → E} (K : ℝ) (B : E) (I O : E →L[ℝ] E)
    (hf : AnalyticAt ℝ F z) (hg : AnalyticAt ℝ G z) :
    AnalyticAt ℝ (seam K z B I O F G) (0, 0) := by
  have hF (L : E →L[ℝ] E) : AnalyticAt ℝ (F ∘ traceMap K z B L) (0, 0) :=
    AnalyticAt.comp (by simpa using hf) (traceMap_analytic ..)
  have hG : AnalyticAt ℝ (G ∘ traceMap K z B I) (0, 0) :=
    AnalyticAt.comp (by simpa using hg) (traceMap_analytic ..)
  exact ((hF I).add (((ContinuousLinearMap.fst ℝ ℝ E).analyticAt (0, 0)).smul hG)).sub (hF O)

end Goldberg.Surgery
