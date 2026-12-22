import Goldberg.DerivativeBounds.ModeSumLog
import Goldberg.DerivativeBounds.NodeThetaAxes

/-! One logarithmic derivative identity for λ suffices. Translation by one
gives the identity for the logarithmic derivative of (1-λ)/λ. -/
noncomputable section
namespace Goldberg.Annular
open Outer UpperHalfPlane Set
open BelgianChocolate.ModularLambdaRatio
open scoped Topology Real
variable {z : ℂ} {L M : C(ℍ,ℂ)}

/-- The single classical modular identity used in this reduction. -/
def LambdaTheta : Prop :=
  ∀ z : ℂ, 0 < z.im →
    deriv (lambdaRatio ∘ ofComplex) z / lambdaRatio (ofComplex z) =
      π * Complex.I * jacobiTheta (z+1)^4

private theorem lambda_diff (hz : 0 < z.im) :
    DifferentiableAt ℂ (lambdaRatio ∘ ofComplex) z := by
  have hd : DifferentiableOn ℂ (lambdaRatio ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  exact hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

private theorem lambda_shift (hz : 0 < z.im) :
    lambdaRatio (ofComplex (z+1)) = lambdaRatio (ofComplex z) / (lambdaRatio (ofComplex z) - 1) := by
  have he : ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
    apply UpperHalfPlane.ext
    rw [modular_T_smul,ofComplex_apply_of_im_pos (z := z+1) (by simpa using hz),
      ofComplex_apply_of_im_pos hz]
    simp [add_comm]
  rw [he,lambdaRatio_T]

theorem LambdaTheta.quotient (hl : LambdaTheta) (hz : 0 < z.im) :
    deriv (lambdaRatio ∘ ofComplex) z /
      (lambdaRatio (ofComplex z) * (1-lambdaRatio (ofComplex z))) =
      π * Complex.I * jacobiTheta z^4 := by
  let P := lambdaRatio ∘ ofComplex
  have hz' : 0 < (z+1).im := by simpa using hz
  have hp : P z ≠ 0 := lambdaRatio_ne_zero _
  have hp' : P z - 1 ≠ 0 := sub_ne_zero.mpr (lambdaRatio_ne_one _)
  have he : P ∘ (fun t : ℂ => t + 1) =ᶠ[𝓝 z] (fun t => P t / (P t - 1)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show z ∈ upperHalfPlaneSet from hz)]
      with t ht
    exact lambda_shift ht
  have hd : HasDerivAt P (deriv P z) z := (lambda_diff hz).hasDerivAt
  have hd' : HasDerivAt P (deriv P (z+1)) (z+1) := (lambda_diff hz').hasDerivAt
  have h := ((hd'.comp z ((hasDerivAt_id' z).add_const 1)).congr_of_eventuallyEq he.symm).unique
    (hd.div (hd.sub_const 1) hp')
  rw [mul_one] at h
  have hs := hl _ hz'
  rw [lambda_shift hz,show z+1+1 = 2+z by ring,jacobiTheta_two_add] at hs
  rw [← hs]
  change deriv P z / (P z * (1-P z)) = deriv P (z + 1) / (P z / (P z - 1))
  rw [h,show 1-P z = -(P z - 1) by ring]
  field_simp
  ring

theorem LambdaTheta.logY (hl : LambdaTheta) (hL : LambdaLog true L) (hz : 0 < z.im) :
    deriv (fun t => L (ofComplex t)) z = π * Complex.I * jacobiTheta (z+1)^4 := by
  have h := (log_holo hL hz).hasDerivAt.cexp
  have he : (fun t => Complex.exp (L (ofComplex t))) = lambdaRatio ∘ ofComplex :=
    funext fun _ => hL _
  have hh := h.deriv
  rw [he,hL] at hh
  rw [← hl z hz,hh]
  change _ = lambdaRatio (ofComplex z) * _ / lambdaRatio (ofComplex z)
  rw [mul_div_cancel_left₀ _ (lambdaRatio_ne_zero _)]

theorem LambdaTheta.logZY (hl : LambdaTheta) (hL : LambdaLog true L) (hM : LambdaLog false M)
    (hz : 0 < z.im) :
    deriv (fun t => M (ofComplex t)) z - deriv (fun t => L (ofComplex t)) z =
      -(π:ℂ) * Complex.I * jacobiTheta z^4 := by
  let P := lambdaRatio ∘ ofComplex
  have hp : P z ≠ 0 := lambdaRatio_ne_zero _
  have hp' : 1-P z ≠ 0 := sub_ne_zero.mpr (lambdaRatio_ne_one _).symm
  have h := (log_holo hM hz).hasDerivAt.cexp
  have he : (fun t => Complex.exp (M (ofComplex t))) = (fun t => 1 - P t) :=
    funext fun _ => hM _
  have hh := h.deriv
  rw [he,hM,deriv_const_sub] at hh
  change -deriv P z = (1-P z) * deriv (fun t => M (ofComplex t)) z at hh
  rw [hl.logY hL hz,← hl z hz,neg_mul,neg_mul,← hl.quotient hz]
  change _ - deriv P z / P z = -(deriv P z / (P z * (1-P z)))
  rw [← (mul_div_cancel_left₀ (deriv (fun t => M (ofComplex t)) z) hp'),← hh]
  field_simp
  ring

end Goldberg.Annular
