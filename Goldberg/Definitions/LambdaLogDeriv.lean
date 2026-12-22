import Goldberg.Shared.ModularLambdaRatio
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The logarithmic derivative of the modular lambda function at infinity.
The simple zero of the cusp coordinate cancels the vanishing exponential
in the chain rule. -/
noncomputable section
open Complex Filter Topology
open UpperHalfPlane hiding I
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg

private def cuspQ (z : ℂ) := Complex.exp (Real.pi * I * z)
private abbrev cuspL := UpperHalfPlane.cuspFunction 2 lambdaRatio

private theorem cuspQ_limit :
    Tendsto (fun w : ℍ => cuspQ w) atImInfty (𝓝 0) := by
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty (h := 2) (by norm_num)
  refine hq.congr' (Eventually.of_forall fun w => ?_)
  change Function.Periodic.qParam 2 (w:ℂ) = cuspQ w
  unfold Function.Periodic.qParam cuspQ
  congr 1
  push_cast
  ring

private theorem cuspL_holo :
    AnalyticOnNhd ℂ cuspL (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  exact (lambdaCusp_differentiableAt (mem_ball_zero_iff.mp hz)).differentiableWithinAt

private theorem ratio_deriv_eq (w : ℍ) (hw : cuspQ w ∈ Metric.ball 0 1) :
    deriv (lambdaRatio ∘ ofComplex) (w:ℂ) =
      deriv cuspL (cuspQ w) * (cuspQ w * (Real.pi * I)) := by
  have hq : HasDerivAt cuspQ (cuspQ w * (Real.pi * I)) (w:ℂ) := by
    unfold cuspQ
    simpa! using ((hasDerivAt_id' (w:ℂ)).const_mul (Real.pi * I)).cexp
  have hl := (cuspL_holo _ hw).differentiableAt.hasDerivAt
  apply HasDerivAt.deriv
  apply (hl.comp (w:ℂ) hq).congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with z hz
  rw [Function.comp_apply,ofComplex_apply_of_im_pos hz]
  exact (lambdaCusp_eq_on_q ⟨z,hz⟩).symm

theorem lambda_log_deriv_limit :
    Tendsto (fun w : ℍ => deriv (lambdaRatio ∘ ofComplex) (w:ℂ) / lambdaRatio w)
      atImInfty (𝓝 (Real.pi * I)) := by
  have hd : Tendsto (fun w : ℍ => deriv cuspL (cuspQ w)) atImInfty (𝓝 (16:ℂ)) := by
    rw [← lambdaCusp_zero_and_deriv.2.deriv]
    exact ((cuspL_holo 0 (by simp)).deriv.continuousAt.tendsto).comp cuspQ_limit
  have hl := (hd.mul (tendsto_const_nhds (x := Real.pi * I))).div
    lambdaRatio_div_q_tendsto (by norm_num)
  rw [mul_div_cancel_left₀ _ (by norm_num : (16:ℂ) ≠ 0)] at hl
  apply hl.congr'
  filter_upwards [cuspQ_limit.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with w hw
  change deriv cuspL (cuspQ w) * (Real.pi * I) / (lambdaRatio w / cuspQ w) = _
  rw [ratio_deriv_eq w hw,div_div_eq_mul_div]
  ring

end Goldberg
