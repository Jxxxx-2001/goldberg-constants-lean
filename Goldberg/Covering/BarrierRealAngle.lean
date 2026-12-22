import Goldberg.Covering.BarrierRealPotential

/-! Exact central value of the analytic potential. -/
noncomputable section
namespace Goldberg.Barrier
open Complex

private theorem atan_ratio (μ : ℝ) :
    Complex.exp (2*((Real.arctan μ:ℂ)*I)) =
      (1 + (μ:ℂ)*I) / (1 - (μ:ℂ)*I) := by
  have h : (1:ℂ) - (μ:ℂ)*I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  rw [two_mul, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Real.sin_arctan,Real.cos_arctan]
  have hs : ((Real.sqrt (1+μ^2):ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have he : ((Real.sqrt (1+μ^2):ℝ):ℂ)^2 = 1 + (μ:ℂ)^2 := by
    rw [← ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [ofReal_div,ofReal_div,ofReal_one]
  field_simp
  rw [he]
  ring_nf
  simp [I_sq]

private theorem center_exp (μ : ℝ) :
    rotated μ I = Complex.exp (((4 * Real.arctan μ - Real.pi/2 : ℝ):ℂ)*I) := by
  have he : (((4 * Real.arctan μ - Real.pi/2 : ℝ):ℂ)*I) =
      -(Real.pi:ℂ) / 2 * I +
      (2*((Real.arctan μ:ℂ)*I)+2*((Real.arctan μ:ℂ)*I)) := by
    rw [ofReal_sub,ofReal_div,ofReal_mul]
    norm_num
    ring
  rw [he,Complex.exp_add,Complex.exp_neg_pi_div_two_mul_I,
    Complex.exp_add,atan_ratio,rotated,N,D]
  rw [show I - (μ:ℂ) = I * (1 + (μ:ℂ)*I) by
        rw [mul_add,mul_one,← mul_assoc,mul_comm I (μ:ℂ),mul_assoc _ I I,I_mul_I]; ring,
      show I + (μ:ℂ) = I * (1 - (μ:ℂ)*I) by
        rw [mul_sub,mul_one,← mul_assoc,mul_comm I (μ:ℂ),mul_assoc _ I I,I_mul_I]; ring]
  rw [mul_assoc I,mul_assoc I,mul_div_mul_left _ _ I_ne_zero,div_mul_div_comm]

theorem center_arg {μ : ℝ} (hp : 0 < μ) (hm : μ < 1) :
    arg (rotated μ I) = 4 * Real.arctan μ - Real.pi/2 := by
  have hlo := Real.arctan_pos.mpr hp
  have hhi := Real.arctan_lt_arctan_iff.mpr hm
  rw [Real.arctan_one] at hhi
  rw [← log_im,center_exp,log_exp]
  · rw [mul_I_im,ofReal_re]
  · rw [mul_I_im,ofReal_re]
    linarith [Real.pi_pos]
  · rw [mul_I_im,ofReal_re]
    linarith [Real.pi_pos]

theorem center_angle {μ : ℝ} (hp : 0 < μ) (hm : μ < 1) :
    Real.pi / 4 * (1 - (potential μ I).re) = Real.arctan μ := by
  rw [potential_re, center_arg hp hm]
  have := Real.pi_pos
  field_simp
  ring
end Goldberg.Barrier
