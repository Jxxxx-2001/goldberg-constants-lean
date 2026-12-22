import Goldberg.DerivativeBounds.NodeThetaAxes

/-! A single vertical growth bound for the three theta constants, including
the range of small imaginary part by modular inversion. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

theorem theta_high {τ : ℂ} (hτ : 1 ≤ τ.im) : ‖jacobiTheta τ‖^4 ≤ 7/5 := by
  let q := exp (π*I*τ)
  have hq : ‖q‖ ≤ 0.043214 := by
    unfold q
    rw [norm_exp,mul_assoc,re_ofReal_mul,I_mul_re]
    exact (Real.exp_le_exp.mpr (show π * -τ.im ≤ -π by nlinarith [Real.pi_pos])).trans
      exp_neg_pi.2
  have he := theta_approx (τ := τ) (q := q) (by linarith) rfl (by linarith)
  have h₁ : ‖approxTheta q‖ ≤ 1.086436 := by
    unfold approxTheta
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_two]
    have hh := (norm_add_le (q+q^4) (q^9)).trans (add_le_add (norm_add_le q (q^4)) le_rfl)
    rw [norm_pow,norm_pow] at hh
    linarith [pow_le_pow_left₀ (norm_nonneg _) hq 4,pow_le_pow_left₀ (norm_nonneg _) hq 9]
  have h₂ : ‖jacobiTheta τ‖ ≤ 1.087 := by
    linarith [norm_sub_norm_le (jacobiTheta τ) (approxTheta q)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₂ 4).trans (by norm_num)

theorem theta_vertical {y : ℝ} (hy : 0 < y) :
    y * ‖jacobiTheta (y*I)‖^4 ≤ 7/5 * max y (1/y) := by
  rcases le_total 1 y with h|h
  · have ha := theta_high (τ := y*I) (by simpa using h)
    rw [mul_comm y]
    exact mul_le_mul ha (le_max_left _ _) hy.le (by norm_num)
  · have hi : 1 ≤ 1/y := (one_le_div hy).mpr h
    have ha := theta_high (τ := (1/y:ℝ)*I) (by simpa using hi)
    rw [theta_axis_fourth hy,show y * (‖jacobiTheta (((1/y:ℝ):ℂ) * I)‖^4 / y^2) =
      ‖jacobiTheta (((1/y:ℝ):ℂ) * I)‖^4 * (1/y) by field_simp]
    exact mul_le_mul ha (le_max_right _ _) (by positivity) (by norm_num)

theorem charTheta_bound (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    τ.im * ‖charTheta a b τ‖^4 ≤ 7/5 * max τ.im (1/τ.im) := by
  have h := (norm_charTheta a b hτ).trans (charTheta_axis a hτ)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 4) hτ.le).trans
    (theta_vertical hτ)

theorem theta₂_bound {τ : ℂ} (hτ : 0 < τ.im) :
    τ.im * ‖halfTheta τ‖^4 ≤ 7/5 * max τ.im (1/τ.im) := by
  rw [← charTheta_half]
  exact charTheta_bound _ _ hτ

theorem theta₃_bound {τ : ℂ} (hτ : 0 < τ.im) :
    τ.im * ‖jacobiTheta τ‖^4 ≤ 7/5 * max τ.im (1/τ.im) := by
  rw [← charTheta_zero]
  exact charTheta_bound _ _ hτ

theorem theta₄_bound {τ : ℂ} (hτ : 0 < τ.im) :
    τ.im * ‖jacobiTheta (τ+1)‖^4 ≤ 7/5 * max τ.im (1/τ.im) := by
  simpa using theta₃_bound (τ := τ+1) (by simpa using hτ)

end Goldberg.Node
