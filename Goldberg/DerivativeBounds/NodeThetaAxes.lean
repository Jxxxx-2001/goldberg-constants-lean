import Goldberg.DerivativeBounds.NodeTheta

/-! Comparison and inversion of theta constants with real characteristics. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

def charTheta (a b : ℝ) (τ : ℂ) :=
  exp (π * I * (a:ℂ)^2 * τ) * jacobiTheta₂ ((a:ℂ)*τ+b) τ

def halfTheta (τ : ℂ) := jacobiTheta₂ (τ/2) τ * exp (π * I * τ/4)

theorem charTheta_zero (τ : ℂ) : charTheta 0 0 τ = jacobiTheta τ := by
  simp [charTheta,jacobiTheta_eq_jacobiTheta₂]

theorem charTheta_half (τ : ℂ) : charTheta (1/2) 0 τ = halfTheta τ := by
  unfold charTheta halfTheta
  push_cast
  rw [mul_comm]
  congr 2 <;> ring

private def term (a b : ℝ) (τ : ℂ) (n : ℤ) :=
  exp (π * I * ((n:ℂ)+a)^2 * τ + 2 * π * I * n * b)

private theorem hasSum_term (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (term a b τ) (charTheta a b τ) := by
  unfold charTheta
  refine ((hasSum_jacobiTheta₂_term _ hτ).mul_left _).congr_fun ?_
  intro n
  unfold jacobiTheta₂_term term
  rw [← exp_add]
  congr 1
  ring

private theorem term_norm (a b : ℝ) (τ : ℂ) (n : ℤ) :
    term a 0 (τ.im * I) n = (‖term a b τ n‖ : ℂ) := by
  unfold term
  rw [norm_exp,Complex.ofReal_exp]
  congr 1
  have h (z : ℂ) :
      π * I * ((n:ℂ)+a)^2 * z + 2 * π * I * n * b =
      ((π * (n+a)^2 : ℝ):ℂ) * (I * z) + ((2*π*n*b:ℝ):ℂ)*I := by
    push_cast
    ring
  rw [h,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    I_re,I_mul_re]
  push_cast
  linear_combination (π:ℂ)*((n:ℂ)+a)^2*τ.im * Complex.I_sq

theorem norm_charTheta (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖charTheta a b τ‖ ≤ ‖charTheta a 0 (τ.im * I)‖ := by
  have hs := hasSum_term a b hτ
  have hi : 0 < ((τ.im:ℂ) * I).im := by simpa using hτ
  rw [← (hasSum_term a 0 hi).tsum_eq,← hs.tsum_eq]
  simp_rw [term_norm a b τ,← Complex.ofReal_tsum,Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n => norm_nonneg _)]
  exact norm_tsum_le_tsum_norm hs.summable.norm

theorem charTheta_inversion (a : ℝ) {τ : ℂ} (ht : τ ≠ 0) :
    charTheta a 0 τ = charTheta 0 a (-1/τ) / (-I * τ) ^ (1/2:ℂ) := by
  unfold charTheta
  simp only [ofReal_zero,zero_pow two_ne_zero,mul_zero,zero_mul,add_zero,zero_add,
    exp_zero, one_mul]
  rw [jacobiTheta₂_functional_equation]
  rw [show (a:ℂ) * τ / τ = a by field_simp,
      show -(π:ℂ) * I * ((a:ℂ)*τ)^2 / τ = -(π * I * (a:ℂ)^2 * τ) by field_simp,
      exp_neg, div_eq_mul_inv (jacobiTheta₂ _ _),one_div]
  field_simp [exp_ne_zero]

private theorem inv_axis {y : ℝ} (hy : 0 < y) : (-1:ℂ) / (y*I) = ((1/y:ℝ):ℂ) * I := by
  have ht : (y:ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  push_cast
  apply (div_eq_iff ht).mpr
  rw [show (1/(y:ℂ)*I)*(y*I) = (1/y * (y:ℂ))*I^2 by ring, one_div, inv_mul_cancel₀
    (ofReal_ne_zero.mpr hy.ne'),one_mul,I_sq]

theorem charTheta_axis (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖charTheta a 0 (y*I)‖ ≤ ‖jacobiTheta (y * I)‖ := by
  have ht : (y:ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have h := inv_axis hy
  rw [← charTheta_zero,charTheta_inversion a ht,charTheta_inversion 0 ht,h,norm_div,norm_div]
  gcongr
  simpa using norm_charTheta 0 a (τ := ((1/y:ℝ):ℂ)*I) (by simpa using one_div_pos.mpr hy)

theorem theta_axis_fourth {y : ℝ} (hy : 0 < y) :
    ‖jacobiTheta (y * I)‖^4 = ‖jacobiTheta (((1/y:ℝ):ℂ) * I)‖^4 / y^2 := by
  have ht : (y:ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have h := inv_axis hy
  rw [← charTheta_zero,charTheta_inversion 0 ht,h,charTheta_zero,norm_div,div_pow]
  have h2 : ((-I * (y * I)) ^ (1/2:ℂ)) ^ 2 = (y:ℂ) := by
    rw [← cpow_mul_nat]
    norm_num
    linear_combination -(y:ℂ)*Complex.I_sq
  rw [show (4:ℕ) = 2*2 by decide,pow_mul ‖_ ^ (1/2:ℂ)‖,← norm_pow _ 2,h2,
    Complex.norm_real,Real.norm_of_nonneg hy.le]

end Goldberg.Node
