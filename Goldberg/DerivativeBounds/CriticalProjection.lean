import Goldberg.DerivativeBounds.CriticalReduce

/-! Recover the derivative of the analytic factor by Cauchy
projection of the logarithmic derivative on an outer circle. No
logarithm branch is chosen for the individual linear factors. -/
namespace Goldberg.Critical
open Complex Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
variable {R : ℝ} {a z : ℂ}

private theorem off_circle (ha : ‖a‖ < R) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) :
    w - a ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  exact ha.ne (mem_sphere_zero_iff_norm.mp hw)

private theorem inv_cont (ha : ‖a‖ < R) :
    ContinuousOn (fun w : ℂ ↦ (w-a)⁻¹) (sphere 0 R) :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw ↦ off_circle ha hw)

/-- Both poles lie inside the contour. Their partial fraction residues
cancel, including in the coalescent case by the power -2 formula. -/
theorem cauchy_pole_zero (ha : ‖a‖ < R) (hz : ‖z‖ < R) :
    (∮ w in C((0 : ℂ), R), (w-a)⁻¹ * (w-z)⁻¹) = 0 := by
  have hR := ((norm_nonneg a).trans ha.le)
  by_cases h : a = z
  · subst z
    simpa [zpow_neg, sq, mul_inv] using
      circleIntegral.integral_sub_zpow_of_ne (n := -2) (by decide) 0 a R
  calc
    _ = ∮ w in C((0 : ℂ), R), (a-z)⁻¹ * ((w-a)⁻¹ - (w-z)⁻¹) := by
      apply circleIntegral.integral_congr hR
      intro w hw
      have h1 := off_circle ha hw
      have h2 := off_circle hz hw
      have h3 := sub_ne_zero.mpr h
      field_simp
      ring
    _ = 0 := by
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub ((inv_cont ha).circleIntegrable hR)
          ((inv_cont hz).circleIntegrable hR),
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha),
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hz),
        sub_self,mul_zero]

variable {n : ℕ} {x : Fin n → ℂ} {f g H : ℂ → ℂ}

private def poles (x : Fin n → ℂ) (z w : ℂ) : ℂ :=
  ∑ i, (w-x i)⁻¹ * (w-z)⁻¹

private theorem int_poles (hx : ∀ i, ‖x i‖ < R) (hz : ‖z‖ < R) :
    CircleIntegrable (poles x z) 0 R ∧ (∮ w in C((0 : ℂ), R), poles x z w) = 0 := by
  let F := fun (i : Fin n) (w : ℂ) ↦ (w-x i)⁻¹ * (w-z)⁻¹
  have hi : ∀ i ∈ Finset.univ, CircleIntegrable (F i) 0 R :=
    fun i _ ↦ ((inv_cont (hx i)).mul (inv_cont hz)).circleIntegrable
      ((norm_nonneg _).trans hz.le)
  constructor
  · simpa only [show poles x z = ∑ i, F i by ext1 w; simp [poles,F]] using
      CircleIntegrable.sum Finset.univ hi
  · exact (circleIntegral.integral_fun_sum hi).trans
      (Finset.sum_eq_zero (fun i _ ↦ cauchy_pole_zero (hx i) hz))

private theorem Factored.integrand (hf : Factored f g x) (hx : ∀ i, ‖x i‖ < R)
    (hr : R < 1) (hz : ‖z‖ < R) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R)
    (hg : DifferentiableAt ℂ g w) :
    logDeriv f w * (w-z)⁻¹ = poles x z w + (w-z)⁻¹ * deriv g w := by
  have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hwR.symm ▸ ((norm_nonneg z).trans_lt hz))
  have eq := hf.radial (hwR.trans_lt hr) hg
    (fun i ↦ sub_ne_zero.mp (off_circle (hx i) hw))
  apply mul_left_cancel₀ hw0
  rw [← mul_assoc,eq,add_mul,mul_add]
  unfold poles
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv,mul_assoc]
  · ring

/-- The marked factors contribute no positive frequencies. -/
theorem Factored.project_logDeriv (hf : Factored f g x) (hx : ∀ i, ‖x i‖ < R)
    (hr : R < 1) (hz : ‖z‖ < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) :
    (∮ w in C((0 : ℂ), R), logDeriv f w * (w-z)⁻¹) = (2 * Real.pi * I) * deriv g z := by
  have hR := (norm_nonneg z).trans hz.le
  have hi := int_poles hx hz
  have hd := hg.deriv.differentiableOn
  have hc : CircleIntegrable (fun w ↦ (w-z)⁻¹ * deriv g w) 0 R :=
    ((inv_cont hz).mul (hd.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR
  refine (circleIntegral.integral_congr (g := fun w ↦ poles x z w + (w-z)⁻¹ * deriv g w)
    hR (fun w hw ↦ hf.integrand hx hr hz hw
      (hg w (sphere_subset_closedBall hw)).differentiableAt)).trans ?_
  rw [circleIntegral.integral_add hi.1 hc,hi.2,zero_add]
  exact hd.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hz)

/-- Positive projection identity. The outer logarithm H may
have arbitrary negative modes and need only be analytic near this circle.
Typically H = n L + Φ ∘ G up to a constant, which can be absorbed in H. -/
theorem Factored.project_outer (hf : Factored f g x) (hx : ∀ i, ‖x i‖ < R)
    (hr : R < 1) (hz : ‖z‖ < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hH : AnalyticOnNhd ℂ H (sphere 0 R))
    (he : ∀ w ∈ sphere (0 : ℂ) R, f =ᶠ[𝓝 w] fun u ↦ u^n * exp (H u)) :
    (∮ w in C((0 : ℂ), R), (w-z)⁻¹ * deriv H w) = (2 * Real.pi * I) * deriv g z := by
  let y : Fin n → ℂ := fun _ ↦ 0
  let F := fun u : ℂ ↦ u^n * exp (H u)
  have hF : Factored F H y := by
    intro w _
    simp [F,y]
  have hR := (norm_nonneg z).trans_lt hz
  have hy : ∀ i, ‖y i‖ < R := fun _ ↦ by simpa [y] using hR
  have hi := int_poles hy hz
  have hc : CircleIntegrable (fun w ↦ (w-z)⁻¹ * deriv H w) 0 R :=
    ((inv_cont hz).mul hH.deriv.continuousOn).circleIntegrable hR.le
  have eq : (∮ w in C((0 : ℂ), R), logDeriv f w * (w-z)⁻¹) =
      ∮ w in C((0 : ℂ), R), poles y z w + (w-z)⁻¹ * deriv H w := by
    apply circleIntegral.integral_congr hR.le
    intro w hw
    dsimp only
    rw [(logDeriv_congr_nhds (he w hw)).eq_of_nhds]
    exact hF.integrand hy hr hz hw (hH w hw).differentiableAt
  rw [circleIntegral.integral_add hi.1 hc,hi.2,zero_add] at eq
  exact eq.symm.trans (hf.project_logDeriv hx hr hz hg)

/-- Integration by parts moves the derivative to the kernel, so
subsequent series estimates need uniform control only of H, not H'. -/
theorem cauchy_parts (hz : ‖z‖ < R) (hH : AnalyticOnNhd ℂ H (sphere 0 R)) :
    (∮ w in C((0 : ℂ), R), ((w-z)⁻¹)^2 * H w) =
    (∮ w in C((0 : ℂ), R), (w-z)⁻¹ * deriv H w) := by
  have hR := ((norm_nonneg _).trans hz.le)
  have hu : CircleIntegrable (fun w ↦ ((w-z)⁻¹)^2 * H w) 0 R :=
    (((inv_cont hz).pow 2).mul hH.continuousOn).circleIntegrable hR
  have hv : CircleIntegrable (fun w ↦ (w-z)⁻¹ * deriv H w) 0 R :=
    ((inv_cont hz).mul hH.deriv.continuousOn).circleIntegrable hR
  symm
  apply sub_eq_zero.mp
  rw [← circleIntegral.integral_sub hv hu]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun w ↦ H w / (w-z)) hR
  intro w hw
  have hn := off_circle hz hw
  have hd := (hH w hw).differentiableAt.hasDerivAt.div ((hasDerivAt_id' w).sub_const z) hn
  convert hd.hasDerivWithinAt using 1
  field_simp

theorem Factored.cauchy_outer (hf : Factored f g x) (hx : ∀ i, ‖x i‖ < R)
    (hr : R < 1) (hz : ‖z‖ < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hH : AnalyticOnNhd ℂ H (sphere 0 R))
    (he : ∀ w ∈ sphere (0 : ℂ) R, f =ᶠ[𝓝 w] fun u ↦ u^n * exp (H u)) :
    (∮ w in C((0 : ℂ), R), ((w-z)⁻¹)^2 * H w) = (2 * Real.pi * I) * deriv g z :=
  (cauchy_parts hz hH).trans (hf.project_outer hx hr hz hg hH he)

end
end Goldberg.Critical
