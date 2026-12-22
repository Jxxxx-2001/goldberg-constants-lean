import Goldberg.DerivativeBounds.CriticalProjection
import Goldberg.DerivativeBounds.AnnularDerivative
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! A single signed mode in the outer logarithm. -/
namespace Goldberg.Critical
open Complex Metric Filter Set MeasureTheory Annular
open scoped Topology
noncomputable section

variable {R : ℝ} {z : ℂ}

private theorem nz_on (hR : 0 < R) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) R) : w ≠ 0 :=
  norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; exact hR)

theorem int_nonpos (hz : ‖z‖ < R) {k : ℤ} (hk : k < 0) :
    (∮ w in C((0 : ℂ), R), (w-z)⁻¹ * w^k) = 0 := by
  have hR := (norm_nonneg _).trans_lt hz
  have hc : ContinuousOn (fun w : ℂ ↦ w^k) (sphere 0 R) :=
    continuousOn_id.zpow₀ k (fun _ hw ↦ Or.inl (nz_on hR hw))
  have hh := hasSum_two_pi_I_cauchyPowerSeries_integral
    (hc.circleIntegrable hR.le) hz
  simp only [sub_zero, zero_add, smul_eq_mul] at hh
  apply hh.unique
  have e : ∀ n : ℕ, (∮ w in C((0 : ℂ), R), (z/w)^n * (w⁻¹ * w^k)) = 0 := by
    intro n
    calc
      _ = ∮ w in C((0 : ℂ), R), z^n * ((w-0)^(k - 1 - n : ℤ)) := by
        apply circleIntegral.integral_congr hR.le
        intro w hw
        have hn := nz_on hR hw
        dsimp only
        rw [sub_zero, zpow_sub₀ hn, zpow_sub₀ hn, zpow_natCast, zpow_one, div_pow]
        ring
      _ = 0 := by
        rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne
          (show k - 1 - (n : ℤ) ≠ -1 by omega), mul_zero]
  simp only [e]
  exact hasSum_zero

/-- The signed frequency response of the Cauchy derivative kernel agrees
with the normalized multiplier of the finite and infinite loss bounds. -/
theorem cauchy_mode (hz : ‖z‖ < R) (k : ℤ) :
    (∮ w in C((0 : ℂ), R), ((w-z)⁻¹)^2 * (w/(R : ℂ))^k) =
      (2 * Real.pi * I) * projectedMonomialDeriv R k z := by
  have hR := (norm_nonneg _).trans_lt hz
  by_cases hk : 0 < k
  · have hd : DifferentiableOn ℂ (projectedMonomial R k) (closedBall 0 R) :=
      fun w _ ↦ (hasDerivAt_projectedMonomial R k w).differentiableAt.differentiableWithinAt
    have e := hd.circleIntegral_one_div_sub_pow_smul 1 (mem_ball_zero_iff.mpr hz)
    rw [iteratedDeriv_one, (hasDerivAt_projectedMonomial R k z).deriv] at e
    have he (w : ℂ) : (w/(R : ℂ))^k = projectedMonomial R k w := by
      simp [projectedMonomial,hk, ← zpow_natCast, Int.toNat_of_nonneg hk.le]
    simp_rw [he]
    simpa only [Nat.factorial_one,Nat.cast_one,div_one,one_div,inv_pow,
      smul_eq_mul] using e
  push Not at hk
  have hd : AnalyticOnNhd ℂ (fun w : ℂ ↦ w^k) (sphere 0 R) := by
    intro w hw
    exact analyticAt_id.zpow (nz_on hR hw)
  have hi := cauchy_parts hz hd
  rw [deriv_zpow'] at hi
  have he : (∮ w in C((0 : ℂ), R), ((w-z)⁻¹)^2 * w^k) = 0 := by
    rw [hi]
    simp only [mul_left_comm _ (k : ℂ), circleIntegral.integral_const_mul,
      int_nonpos hz (show k-1 < 0 by omega),mul_zero]
  calc
    _ = ∮ w in C((0 : ℂ), R), (((R : ℂ)^k)⁻¹) * (((w-z)⁻¹)^2 * w^k) := by
      apply circleIntegral.integral_congr hR.le
      intro w _
      dsimp only
      rw [div_zpow,div_eq_mul_inv]
      ring
    _ = _ := by
      rw [circleIntegral.integral_const_mul,he]
      simp [projectedMonomialDeriv, not_lt.mpr hk]

end
end Goldberg.Critical
