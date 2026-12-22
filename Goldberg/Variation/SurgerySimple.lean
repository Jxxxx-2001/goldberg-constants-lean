import Goldberg.Variation.Surgery

open Filter
open scoped Topology
noncomputable section
namespace Goldberg.Surgery

/-- A neighbourhood of the original marked point has nondegenerate vertical
direction. The proof only uses continuity of the total real derivative. -/
theorem vertical_nonzero {φ : ℝ × ℂ → ℂ} {p V : ℂ}
    (ha : AnalyticAt ℝ φ (0,p)) (hd : HasFDerivAt φ (jac V) (0,p)) :
    ∀ᶠ x in 𝓝 ((0 : ℝ), p), fderiv ℝ φ x (0,1) ≠ 0 := by
  have hc : ContDiffAt ℝ 1 φ (0,p) := ha.contDiffAt
  have hcf : ContinuousAt (fderiv ℝ φ) (0,p) := hc.continuousAt_fderiv (by simp)
  have h : ContinuousAt (fun x => fderiv ℝ φ x (0,1)) (0,p) :=
    hcf.clm_apply continuousAt_const
  exact h.eventually_ne (by simp [hd.fderiv])

/-- The complex derivative, when it exists, agrees with the vertical real
direction evaluated on one. -/
theorem vertical_eq {φ : ℝ × ℂ → ℂ} {t : ℝ} {z d : ℂ}
    (hd : DifferentiableAt ℝ φ (t,z)) (hc : HasDerivAt (fun u => φ (t,u)) d z) :
    fderiv ℝ φ (t,z) (0,1) = d := by
  have hι := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hcomp := hd.hasFDerivAt.comp z hι
  have he := hcomp.unique (hc.hasFDerivAt.restrictScalars ℝ)
  simpa using DFunLike.congr_fun he (1 : ℂ)

/-- Nonvanishing holds all along a moving branch, with complex differentiability
only requested at the points of that branch. -/
theorem simple_branch {φ : ℝ × ℂ → ℂ} {p V : ℂ} {w : ℝ → ℂ}
    (ha : AnalyticAt ℝ φ (0,p)) (hd : HasFDerivAt φ (jac V) (0,p))
    (hw : Tendsto w (𝓝 0) (𝓝 p))
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (fun z => φ (t,z)) (w t)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun z => φ (t,z)) (w t) ≠ 0 := by
  have ht : Tendsto (fun t => (t, w t)) (𝓝 0) (𝓝 ((0 : ℝ),p)) :=
    tendsto_id.prodMk_nhds hw
  filter_upwards [ht.eventually (vertical_nonzero ha hd), ht.eventually ha.eventually_analyticAt,
    hc] with t hn h ht'
  rw [← vertical_eq (φ := φ) (t := t) (z := w t) h.differentiableAt ht'.hasDerivAt]
  exact hn

end Goldberg.Surgery
