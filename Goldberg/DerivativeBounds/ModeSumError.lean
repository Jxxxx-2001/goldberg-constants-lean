import Goldberg.DerivativeBounds.ModeSumLambda
import Goldberg.DerivativeBounds.NodeThetaTransform

/-! The two discrepancies for the proposed logarithmic derivative of λ
transform by the two-dimensional representation of the anharmonic group. -/
noncomputable section
namespace Goldberg.Annular.LambdaError
open UpperHalfPlane Node
open BelgianChocolate.ModularLambdaRatio
open scoped Topology Real
set_option maxHeartbeats 800000

def P := lambdaRatio ∘ ofComplex
def A (z : ℂ) := deriv P z / P z
def B (z : ℂ) := deriv P z / (P z * (1 - P z))
def R (z : ℂ) := A z - π * Complex.I * jacobiTheta (z+1)^4
def Q (z : ℂ) := B z - π * Complex.I * jacobiTheta z^4

variable {z : ℂ}

theorem analytic_P (hz : 0 < z.im) : AnalyticAt ℂ P z := by
  have hd : DifferentiableOn ℂ P upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem nonzero (z : ℂ) : P z ≠ 0 := lambdaRatio_ne_zero _
theorem omit_one (z : ℂ) : 1 - P z ≠ 0 := sub_ne_zero.mpr (lambdaRatio_ne_one _).symm

theorem holo_R (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ R z := by
  have hp := analytic_P hz
  have hθ : DifferentiableAt ℂ (fun t => jacobiTheta (t+1)) z :=
    DifferentiableAt.comp (f := fun t : ℂ => t+1) (g := jacobiTheta) z
      (differentiableAt_jacobiTheta (τ := z+1) (by simpa using hz))
      ((differentiableAt_id (𝕜 := ℂ) (x := z)).add_const 1)
  have hA : DifferentiableAt ℂ A z := hp.deriv.differentiableAt.fun_div hp.differentiableAt (nonzero z)
  exact hA.sub ((hθ.pow 4).const_mul ((π:ℂ)*Complex.I))

theorem holo_Q (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ Q z := by
  have hp := analytic_P hz
  have h := hp.differentiableAt
  have hB : DifferentiableAt ℂ B z := hp.deriv.differentiableAt.fun_div (h.mul (h.const_sub 1))
    (mul_ne_zero (nonzero z) (omit_one z))
  have hθ := differentiableAt_jacobiTheta hz
  exact hB.sub ((hθ.pow 4).const_mul ((π:ℂ)*Complex.I))

theorem P_T (hz : 0 < z.im) : P (z+1) = P z / (P z - 1) := by
  have he : ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
    apply UpperHalfPlane.ext
    rw [modular_T_smul,ofComplex_apply_of_im_pos (z := z+1) (by simpa using hz),
      ofComplex_apply_of_im_pos hz]
    simp [add_comm]
  simp only [P,Function.comp_apply,he,lambdaRatio_T]

theorem P_S (hz : 0 < z.im) : P (-1/z) = 1 - P z := by
  have he : -1/z = ((ModularGroup.S • ofComplex z:ℍ):ℂ) := by
    rw [modular_S_smul,ofComplex_apply_of_im_pos hz]
    simp [neg_div]
  simp only [P,Function.comp_apply,he,ofComplex_apply,lambdaRatio_S]

theorem deriv_T (hz : 0 < z.im) : deriv P (z+1) = -deriv P z / (P z - 1)^2 := by
  have hz' : 0 < (z+1).im := by simpa using hz
  have hp' : P z - 1 ≠ 0 := sub_ne_zero.mpr (lambdaRatio_ne_one _)
  have he : P ∘ (fun t : ℂ => t + 1) =ᶠ[𝓝 z] (fun t => P t / (P t - 1)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show z ∈ upperHalfPlaneSet from hz)]
      with t ht
    exact P_T ht
  have hd := (analytic_P hz).differentiableAt.hasDerivAt
  have hd' := (analytic_P hz').differentiableAt.hasDerivAt
  have h := ((hd'.comp z ((hasDerivAt_id' z).add_const 1)).congr_of_eventuallyEq he.symm).unique
    (hd.div (hd.sub_const 1) hp')
  rw [mul_one] at h
  rw [h]
  ring

theorem deriv_S (hz : 0 < z.im) : deriv P (-1/z) = -z^2 * deriv P z := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have hz' : 0 < (-1/z).im := by
    have h : -1/z = ((ModularGroup.S • ofComplex z:ℍ):ℂ) := by
      rw [modular_S_smul,ofComplex_apply_of_im_pos hz]
      simp [neg_div]
    rw [h]
    exact (ModularGroup.S • ofComplex z).im_pos
  have he : P ∘ (fun t : ℂ => -1/t) =ᶠ[𝓝 z] (fun t => 1 - P t) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show z ∈ upperHalfPlaneSet from hz)]
      with t ht
    exact P_S ht
  have hd := (analytic_P hz).differentiableAt.hasDerivAt
  have hd' := (analytic_P hz').differentiableAt.hasDerivAt
  have h := ((hd'.comp z ((hasDerivAt_const z (-1:ℂ)).fun_div (hasDerivAt_id' z) hn)).congr_of_eventuallyEq
    he.symm).unique (hd.const_sub 1)
  simp only [zero_mul,mul_one,sub_neg_eq_add,zero_add] at h
  field_simp at h
  rw [neg_div,neg_mul]
  exact h

theorem translate (z : ℂ) (hz : 0 < z.im) : R (z+1) = Q z ∧ Q (z+1) = R z := by
  have h := nonzero z
  have h' : P z - 1 ≠ 0 := sub_ne_zero.mpr (lambdaRatio_ne_one _)
  have h₁ : A (z+1) = B z := by
    rw [A,B,deriv_T hz,P_T hz,show 1-P z = -(P z - 1) by ring]
    field_simp
  have h₂ : B (z+1) = A z := by
    rw [B,A,deriv_T hz,P_T hz,show 1-P z / (P z - 1) = -1/(P z - 1) by field_simp; ring]
    field_simp
  simp only [R,Q,h₁,h₂,show z+1+1 = 2+z by ring,jacobiTheta_two_add,and_self]

theorem invert (z : ℂ) (hz : 0 < z.im) :
    R (-1/z) = z^2 * (R z - Q z) ∧ Q (-1/z) = -z^2 * Q z := by
  have h := nonzero z
  have h' := omit_one z
  have h₁ : A (-1/z) = z^2 * (A z - B z) := by
    rw [A,A,B,deriv_S hz,P_S hz]
    field_simp
    ring
  have h₂ : B (-1/z) = -z^2 * B z := by
    rw [B,B,deriv_S hz,P_S hz,sub_sub_cancel]
    ring
  simp only [R,Q,h₁,h₂,theta_three_S hz,theta_four_S hz]
  constructor <;> ring

theorem identity (hr : ∀ z : ℂ, 0 < z.im → R z = 0) : LambdaTheta :=
  fun z hz => sub_eq_zero.mp (hr z hz)

open Filter
theorem theta_limit {f : ℍ → ℂ} (hf : ∀ w : ℍ, (f w).im = w.im) :
    Tendsto (fun w : ℍ => jacobiTheta (f w)) atImInfty (𝓝 1) := by
  have h : Tendsto f atImInfty (comap Complex.im atTop) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def,hf] using
      (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap)
  have he : Tendsto (fun z : ℂ => Real.exp (-π * z.im)) (comap Complex.im atTop) (𝓝 0) := by
    have hi : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
    exact Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have ht := (isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto he).comp h
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using ht.add_const (1:ℂ)

theorem limits
    (ha : Tendsto (fun w : ℍ => deriv (lambdaRatio ∘ ofComplex) (w:ℂ) / lambdaRatio w)
      atImInfty (𝓝 (π * Complex.I))) :
    Tendsto (fun w : ℍ => R w) atImInfty (𝓝 0) ∧
      Tendsto (fun w : ℍ => Q w) atImInfty (𝓝 0) := by
  have ht := theta_limit (f := fun w : ℍ => (w:ℂ)+1) (by intro w; simp)
  have ht' := theta_limit (f := fun w : ℍ => (w:ℂ)) (fun _ => rfl)
  have ha' : Tendsto (fun w : ℍ => A w) atImInfty (𝓝 (π * Complex.I)) := by
    simpa only [A,P,Function.comp_apply,ofComplex_apply] using ha
  have hp : Tendsto (fun w : ℍ => P w) atImInfty (𝓝 0) := by
    simpa only [P,Function.comp_apply,ofComplex_apply] using lambdaRatio_tendsto_zero
  have hb : Tendsto (fun w : ℍ => B w) atImInfty (𝓝 (π * Complex.I)) := by
    have hv := ha'.div (hp.const_sub 1) (by simp)
    rw [sub_zero,div_one] at hv
    simp only [B,div_mul_eq_div_div]
    exact hv
  constructor
  · simpa only [R,one_pow,mul_one,sub_self] using ha'.sub ((ht.pow 4).const_mul (π * Complex.I))
  · simpa only [Q,one_pow,mul_one,sub_self] using hb.sub ((ht'.pow 4).const_mul (π * Complex.I))

end Goldberg.Annular.LambdaError
