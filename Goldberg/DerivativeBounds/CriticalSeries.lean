import Goldberg.DerivativeBounds.CriticalModes

/-! Absolute series on one outer circle give the analytic
factor derivative. Frequencies may repeat. -/
namespace Goldberg.Critical

open Complex Metric Filter Set MeasureTheory Annular
open scoped Topology
noncomputable section

variable {R : ℝ} {z : ℂ} {ι : Type*} [Countable ι]

theorem cauchy_modes {H : ℂ → ℂ} (hz : ‖z‖ < R) (k : ι → ℤ) (c : ι → ℂ)
    (hc : Summable (fun i ↦ ‖c i‖))
    (he : ∀ w ∈ sphere (0 : ℂ) R, H w = ∑' i, c i * (w / (R : ℂ)) ^ k i) :
    HasSum (fun i ↦ c i * ((2 * Real.pi * I) * projectedMonomialDeriv R (k i) z))
      (∮ w in C((0 : ℂ), R), ((w-z)⁻¹)^2 * H w) := by
  have hR := (norm_nonneg _).trans_lt hz
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let F (i : ι) (w : ℂ) := ((w-z)⁻¹)^2 * (c i * (w / (R : ℂ)) ^ k i)
  have hn (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) : w - z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hz.ne (mem_sphere_zero_iff_norm.mp hw)
  have hf (i : ι) : ContinuousOn (F i) (sphere 0 R) := by
    have hx : ContinuousOn (fun w : ℂ ↦ (w-z)⁻¹) (sphere 0 R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hn
    have hv : ContinuousOn (fun w : ℂ ↦ w / (R : ℂ)) (sphere 0 R) :=
      continuousOn_id.div_const _
    exact (hx.pow 2).mul (continuousOn_const.mul (hv.zpow₀ (k i) fun w hw ↦
      Or.inl (div_ne_zero (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hR)) hR0)))
  have hb (i : ι) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
      ‖F i w‖ ≤ (R-‖z‖)⁻¹^2 * ‖c i‖ := by
    have hwR := mem_sphere_zero_iff_norm.mp hw
    have hv := norm_sub_norm_le w z
    rw [hwR] at hv
    simp only [F, norm_mul,norm_pow,norm_inv,norm_zpow,norm_div,hwR,norm_real,
      Real.norm_of_nonneg hR.le,div_self hR.ne',one_zpow,mul_one]
    have hh : ‖w-z‖⁻¹ ≤ (R-‖z‖)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hz) hv
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (norm_nonneg _)
  have hu : TendstoUniformlyOn (fun S : Finset ι ↦ fun w ↦ ∑ i ∈ S, F i w)
      (fun w ↦ ((w-z)⁻¹)^2 * H w) atTop (sphere 0 R) := by
    apply (tendstoUniformlyOn_tsum (hc.mul_left ((R-‖z‖)⁻¹^2)) hb).congr_right
    intro w hw
    dsimp only [F]
    rw [he w hw,tsum_mul_left]
  have ht := hu.tendsto_circleIntegral_of_continuousOn hR.le
    (Eventually.of_forall fun S ↦ continuousOn_finsetSum _ fun i _ ↦ hf i)
  have eq (i : ι) : (∮ w in C((0 : ℂ), R), F i w) =
      c i * ((2 * Real.pi * I) * projectedMonomialDeriv R (k i) z) := by
    simp only [F,mul_left_comm _ (c i),circleIntegral.integral_const_mul,cauchy_mode hz]
  have hs (S : Finset ι) : (∮ w in C((0 : ℂ), R), ∑ i ∈ S, F i w) =
      ∑ i ∈ S, c i * ((2 * Real.pi * I) * projectedMonomialDeriv R (k i) z) :=
    (circleIntegral.integral_fun_sum (s := S) (f := F)
      fun i _ ↦ (hf i).circleIntegrable hR.le).trans (Finset.sum_congr rfl (fun i _ ↦ eq i))
  simp only [hs] at ht
  exact ht

theorem Factored.hasSum_deriv_of_outer {n : ℕ} {x : Fin n → ℂ} {f g H : ℂ → ℂ}
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ < R)
    (hr : R < 1) (hz : ‖z‖ < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hH : AnalyticOnNhd ℂ H (sphere 0 R))
    (he : ∀ w ∈ sphere (0 : ℂ) R, f =ᶠ[𝓝 w] fun u ↦ u^n * exp (H u))
    (k : ι → ℤ) (c : ι → ℂ) (hc : Summable (fun i ↦ ‖c i‖))
    (hs : ∀ w ∈ sphere (0 : ℂ) R, H w = ∑' i, c i * (w / (R : ℂ)) ^ k i) :
    HasSum (fun i ↦ c i * projectedMonomialDeriv R (k i) z) (deriv g z) := by
  let p : ℂ := 2 * Real.pi * I
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hi := cauchy_modes hz k c hc hs
  rw [hf.cauchy_outer hx hr hz hg hH he] at hi
  have ht := hi.mul_left p⁻¹
  have hmul (i : ι) : p⁻¹ * (c i * (p * projectedMonomialDeriv R (k i) z)) =
      c i * projectedMonomialDeriv R (k i) z := by
    rw [mul_left_comm,inv_mul_cancel_left₀ hp]
  change HasSum (fun i ↦ p⁻¹ * (c i * (p * projectedMonomialDeriv R (k i) z)))
    (p⁻¹ * (p * deriv g z)) at ht
  simpa only [hmul,inv_mul_cancel_left₀ hp] using ht
end
end Goldberg.Critical
