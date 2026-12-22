import Goldberg.DerivativeBounds.AnnularFourier
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.ZPow

open AddCircle MeasureTheory Set
open scoped ComplexConjugate

namespace Goldberg.Annular

set_option maxHeartbeats 800000

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Restrict the complex logarithm of the lift ratio to the circle of radius
`ρ`, parametrized by the standard additive circle. -/
noncomputable def circularTrace (L : ℂ → ℂ) (ρ : ℝ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  L ((ρ : ℂ) * fourier 1 x)

/-- A Laurent coefficient recovered from the circular trace at radius `ρ`. -/
noncomputable def circularLaurentCoeff (L : ℂ → ℂ) (ρ : ℝ) (k : ℤ) : ℂ :=
  (ρ : ℂ) ^ (-k) * fourierCoeff (circularTrace L ρ) k

private theorem fourier_phase (k : ℤ) (θ : ℝ) :
    fourier k (θ : AddCircle (2 * Real.pi)) = Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

private theorem circularTrace_coe (L : ℂ → ℂ) (ρ θ : ℝ) :
    circularTrace L ρ (θ : AddCircle (2 * Real.pi)) = L (circleMap 0 ρ θ) := by
  rw [circularTrace, fourier_phase, circleMap_zero, zpow_one]

private theorem circularLaurentCoeff_eq_integral (L : ℂ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (k : ℤ) :
    circularLaurentCoeff L ρ k =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z ↦ z⁻¹ * (z ^ (-k) * L z)) 0 ρ := by
  have hint (θ : ℝ) :
      deriv (circleMap 0 ρ) θ •
        ((circleMap 0 ρ θ)⁻¹ * ((circleMap 0 ρ θ) ^ (-k) * L (circleMap 0 ρ θ))) =
      (Complex.I * (ρ : ℂ) ^ (-k)) *
        (fourier (-k) (θ : AddCircle (2 * Real.pi)) •
          circularTrace L ρ (θ : AddCircle (2 * Real.pi))) := by
    let w := circleMap 0 ρ θ
    have hw : w ≠ 0 := circleMap_ne_center hρ.ne'
    have hpow : w ^ (-k) = (ρ : ℂ) ^ (-k) * fourier (-k) (θ : AddCircle (2 * Real.pi)) := by
      dsimp only [w]
      rw [circleMap_zero, mul_zpow, fourier_phase]
    rw [deriv_circleMap, circularTrace_coe]
    simp only [smul_eq_mul]
    change w * Complex.I * (w⁻¹ * (w ^ (-k) * L w)) = _
    rw [hpow]
    calc
      _ = (w * w⁻¹) * ((Complex.I * (ρ : ℂ) ^ (-k)) *
          (fourier (-k) (θ : AddCircle (2 * Real.pi)) * L w)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hw, one_mul]
  rw [circularLaurentCoeff, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, circleIntegral]
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hπ, Complex.I_ne_zero]

/-- The normalized Fourier integral is the same on all interior circles. -/
theorem circularLaurentCoeff_radius_independent {L : ℂ → ℂ} {r ρ σ : ℝ}
    (hr : 0 < r) (hρ : ρ ∈ Ioo r 1) (hσ : σ ∈ Ioo r 1)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (k : ℤ) : circularLaurentCoeff L ρ k = circularLaurentCoeff L σ k := by
  have hordered {a b : ℝ} (ha : a ∈ Ioo r 1) (hb : b ∈ Ioo r 1) (hab : a ≤ b) :
      circularLaurentCoeff L b k = circularLaurentCoeff L a k := by
    have ha₀ : 0 < a := hr.trans ha.1
    have hb₀ : 0 < b := hr.trans hb.1
    rw [circularLaurentCoeff_eq_integral L hb₀, circularLaurentCoeff_eq_integral L ha₀]
    apply congrArg (fun q : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * q)
    have hdiff (z : ℂ) (hz : ‖z‖ ∈ Ioo r 1) :
        DifferentiableAt ℂ (fun z ↦ z ^ (-k) * L z) z :=
      (differentiableAt_id.zpow (Or.inl (norm_pos_iff.mp (hr.trans hz.1)))).mul (hL z hz)
    have hc : ContinuousOn (fun z : ℂ ↦ z ^ (-k) * L z)
        (Metric.closedBall 0 b \ Metric.ball 0 a) := by
      intro z hz
      have hz' : a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
        simpa [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_lt, and_comm] using hz
      exact (hdiff z ⟨ha.1.trans_le hz'.1, hz'.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ (Metric.ball (0 : ℂ) b \ Metric.closedBall 0 a) \ (∅ : Set ℂ),
        DifferentiableAt ℂ (fun z ↦ z ^ (-k) * L z) z := by
      intro z hz
      have hz' : a < ‖z‖ ∧ ‖z‖ < b := by
        simpa [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le, and_comm] using hz
      exact hdiff z ⟨ha.1.trans hz'.1, hz'.2.trans hb.2⟩
    simpa only [sub_zero, smul_eq_mul] using
      Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
        ha₀ hab Set.countable_empty hc hd
  rcases le_total ρ σ with h | h
  · exact (hordered hρ hσ h).symm
  · exact hordered hσ hρ h

private theorem norm_tracePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (x : AddCircle (2 * Real.pi)) :
    ‖(ρ : ℂ) * fourier 1 x‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, fourier_apply, Circle.norm_coe, mul_one]

/-- The limiting mean and two frequency inequalities are consequences of
interior differentiability and the annular range alone. -/
theorem circularLiftBoundaryBounds
    {L : ℂ → ℂ} {r ρ₀ J : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hρ₀ : ρ₀ ∈ Ioo r 1) (hJ : 0 < J)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1)
    {j : ℕ} (hj : 0 < j) :
    let B := Real.log (r / J)
    let ξ := -(circularLaurentCoeff L ρ₀ 0).re
    let cj := circularLaurentCoeff L ρ₀ j
    let cn := circularLaurentCoeff L ρ₀ (-(j : ℤ))
    0 ≤ ξ ∧ ξ ≤ B ∧ ‖cj + conj cn‖ ≤ 2 * ξ ∧
    ‖((r ^ j : ℝ) : ℂ) * cj + ((r ^ j : ℝ) : ℂ)⁻¹ * conj cn‖ ≤ 2 * (B - ξ) := by
  let coeff := circularLaurentCoeff L ρ₀
  have htrace (ρ : ℝ) (hρ : ρ ∈ Ioo r 1) : Continuous (circularTrace L ρ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : ‖(ρ : ℂ) * fourier 1 x‖ ∈ Ioo r 1 := by
      rwa [norm_tracePoint (hr₀.trans hρ.1).le]
    have hd : Continuous (fun y : AddCircle (2 * Real.pi) ↦ (ρ : ℂ) * fourier 1 y) :=
      continuous_const.mul (map_continuous (fourier 1))
    exact (hL _ hx).continuousAt.comp (f := fun y ↦ (ρ : ℂ) * fourier 1 y) hd.continuousAt
  have hreal (ρ : ℝ) (hρ : ρ ∈ Ioo r 1) (x : AddCircle (2 * Real.pi)) :
      Real.log J - Real.log ρ ≤ (circularTrace L ρ x).re ∧
      (circularTrace L ρ x).re ≤ -Real.log ρ := by
    let z : ℂ := (ρ : ℂ) * fourier 1 x
    have hρ' : 0 < ρ := hr₀.trans hρ.1
    have hz : ‖z‖ = ρ := norm_tracePoint hρ'.le x
    have hG' := hG z (hz.symm ▸ hρ)
    have hn : ‖z * Complex.exp (L z)‖ = ρ * Real.exp (L z).re := by
      rw [norm_mul, hz, Complex.norm_exp]
    have hl := Real.log_le_log hJ hG'.1.le
    have hu := Real.log_le_log (hJ.trans hG'.1) hG'.2.le
    rw [hn, Real.log_mul hρ'.ne' (Real.exp_pos _).ne', Real.log_exp] at hl hu
    rw [Real.log_one] at hu
    change Real.log J - Real.log ρ ≤ (L z).re ∧ (L z).re ≤ -Real.log ρ
    exact ⟨by linarith, by linarith⟩
  have hcoeff (ρ : ℝ) (hρ : ρ ∈ Ioo r 1) (k : ℤ) :
      fourierCoeff (circularTrace L ρ) k = (ρ : ℂ) ^ k * coeff k := by
    have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr₀.trans hρ.1).ne'
    dsimp only [coeff]
    rw [← circularLaurentCoeff_radius_independent hr₀ hρ hρ₀ hL,
      circularLaurentCoeff, zpow_neg, ← mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero _ hne), one_mul]
  exact annularBoundaryBounds hr₀ hr₁ hJ htrace hreal hcoeff hj

/-- A degree-one lift given as z exp L bounds the target inner radius. -/
theorem innerRadius_le_of_lift {L : ℂ → ℂ} {r J : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hJ : 0 < J)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1) :
    J ≤ r := by
  obtain ⟨ρ, hρ⟩ := exists_between hr₁
  obtain ⟨hξ, hB, _⟩ := circularLiftBoundaryBounds hr₀ hr₁
    (show ρ ∈ Ioo r 1 from hρ) hJ hL hG (j := 1) one_pos
  exact (one_le_div hJ).mp ((Real.log_nonneg_iff (div_pos hr₀ hJ)).mp (hξ.trans hB))

/-- Frequency bounds for an analytic logarithm of the lift ratio whose
exponentiated lift takes values in the target annulus. -/
theorem circularLiftCoefficientBounds
    {L : ℂ → ℂ} {r ρ₀ J P S : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hρ₀ : ρ₀ ∈ Ioo r 1) (hJ : 0 < J)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1)
    {j : ℕ} (hj : 0 < j)
    (hP : let B := Real.log (r / J)
          let ξ := -(circularLaurentCoeff L ρ₀ 0).re
          2 * (ξ + r * (B - ξ)) / (1 - r ^ 2) ≤ P)
    (hS : let B := Real.log (r / J)
          let ξ := -(circularLaurentCoeff L ρ₀ 0).re
          2 * (B - ξ + r * ξ) / (1 - r ^ 2) ≤ S) :
    ‖circularLaurentCoeff L ρ₀ j‖ ≤ P ∧ ‖circularLaurentCoeff L ρ₀ (-(j : ℤ))‖ ≤ S * r ^ j := by
  obtain ⟨hξ₀, hξB, hout, hin⟩ :=
    circularLiftBoundaryBounds hr₀ hr₁ hρ₀ hJ hL hG hj
  exact liftCoefficientBounds hr₀ hr₁ hj hξ₀ hξB hout hin hP hS

end Goldberg.Annular
