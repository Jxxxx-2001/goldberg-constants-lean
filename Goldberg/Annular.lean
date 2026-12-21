import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier coefficient bounds for the annular lift. -/

namespace Goldberg.Annular

/-- Eliminate the two boundary combinations at scale a. The unknown y
has already been rescaled by the inverse inner radius at this frequency. -/
theorem eliminateBoundaryCombinations
    {a p s : ℝ} {x y : ℂ}
    (ha : 0 ≤ a) (ha₁ : a < 1)
    (h₁ : ‖x + (a : ℂ) * y‖ ≤ p) (h₂ : ‖(a : ℂ) * x + y‖ ≤ s) :
    ‖x‖ ≤ (p + a * s) / (1 - a ^ 2) ∧
    ‖y‖ ≤ (s + a * p) / (1 - a ^ 2) := by
  have hd : 0 < 1 - a ^ 2 := by nlinarith [sq_nonneg (1 - a)]
  have hnorm (z : ℂ) : ‖(a : ℂ) * z‖ = a * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  have hden (z : ℂ) : ‖((1 - a ^ 2 : ℝ) : ℂ) * z‖ = (1 - a ^ 2) * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  constructor
  · apply (le_div_iff₀ hd).mpr
    calc
      ‖x‖ * (1 - a ^ 2) = ‖((1 - a ^ 2 : ℝ) : ℂ) * x‖ := by
        rw [hden, mul_comm]
      _ = ‖(x + (a : ℂ) * y) - (a : ℂ) * ((a : ℂ) * x + y)‖ := by
        push_cast
        ring_nf
      _ ≤ ‖x + (a : ℂ) * y‖ + ‖(a : ℂ) * ((a : ℂ) * x + y)‖ := norm_sub_le _ _
      _ ≤ p + a * s := by
        rw [hnorm]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha)
  · apply (le_div_iff₀ hd).mpr
    calc
      ‖y‖ * (1 - a ^ 2) = ‖((1 - a ^ 2 : ℝ) : ℂ) * y‖ := by
        rw [hden, mul_comm]
      _ = ‖((a : ℂ) * x + y) - (a : ℂ) * (x + (a : ℂ) * y)‖ := by
        push_cast
        ring_nf
      _ ≤ ‖(a : ℂ) * x + y‖ + ‖(a : ℂ) * (x + (a : ℂ) * y)‖ := norm_sub_le _ _
      _ ≤ s + a * p := by
        rw [hnorm]
        exact add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ ha)

private theorem boundaryBound_mono {a r p s : ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) (hr : r < 1) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (p + a * s) / (1 - a ^ 2) ≤ (p + r * s) / (1 - r ^ 2) := by
  have hr₀ : 0 ≤ r := ha.trans har
  have hd : 0 < 1 - r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have hpow : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha har 2
  exact div_le_div₀ (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_right har hs) p)
    hd (sub_le_sub_left hpow 1)

/-- The outer and inner Fourier bounds imply the frequency-independent bounds
P and S on the Laurent coefficients of the lift. -/
theorem liftCoefficientBounds
    {r B ξ P S : ℝ} {j : ℕ} {cPos cNeg : ℂ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hj : 0 < j)
    (hξ₀ : 0 ≤ ξ) (hξB : ξ ≤ B)
    (houter : ‖cPos + star cNeg‖ ≤ 2 * ξ)
    (hinner : ‖((r ^ j : ℝ) : ℂ) * cPos + ((r ^ j : ℝ) : ℂ)⁻¹ * star cNeg‖
      ≤ 2 * (B - ξ))
    (hP : 2 * (ξ + r * (B - ξ)) / (1 - r ^ 2) ≤ P)
    (hS : 2 * (B - ξ + r * ξ) / (1 - r ^ 2) ≤ S) :
    ‖cPos‖ ≤ P ∧ ‖cNeg‖ ≤ S * r ^ j := by
  have ha₀ : 0 < r ^ j := pow_pos hr₀ _
  have har : r ^ j ≤ r := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hr₀.le (pow_le_one₀ hr₀.le hr₁.le)
  have haC : (((r ^ j : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  let y : ℂ := ((r ^ j : ℝ) : ℂ)⁻¹ * star cNeg
  have hy : ((r ^ j : ℝ) : ℂ) * y = star cNeg := by
    dsimp only [y]
    rw [← mul_assoc, mul_inv_cancel₀ haC, one_mul]
  have houter' : ‖cPos + ((r ^ j : ℝ) : ℂ) * y‖ ≤ 2 * ξ := by
    rw [hy]
    exact houter
  obtain ⟨hx, hy'⟩ := eliminateBoundaryCombinations ha₀.le (har.trans_lt hr₁) houter' hinner
  have hp₀ : 0 ≤ 2 * ξ := by positivity
  have hs₀ : 0 ≤ 2 * (B - ξ) := by positivity
  have hx' : ‖cPos‖ ≤ P := hx.trans <|
    (boundaryBound_mono ha₀.le har hr₁ hp₀ hs₀).trans <| by
      convert hP using 1; ring
  have hy'' : ‖y‖ ≤ S := hy'.trans <|
    (boundaryBound_mono ha₀.le har hr₁ hs₀ hp₀).trans <| by
      convert hS using 1; ring
  refine ⟨hx', ?_⟩
  calc
    ‖cNeg‖ = ‖((r ^ j : ℝ) : ℂ) * y‖ := by
      rw [hy]
      exact (Complex.norm_conj cNeg).symm
    _ = ‖y‖ * r ^ j := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀.le, mul_comm]
    _ ≤ S * r ^ j := mul_le_mul_of_nonneg_right hy'' ha₀.le

end Goldberg.Annular
