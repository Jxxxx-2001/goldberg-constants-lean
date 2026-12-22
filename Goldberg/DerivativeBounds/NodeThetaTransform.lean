import Goldberg.DerivativeBounds.NodeJacobi

/-! Weight-two inversion of the integral theta constants raised to
the fourth power. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

theorem charTheta_four (z : ℂ) : charTheta 0 (1/2) z = jacobiTheta (z+1) := by
  simp only [charTheta,ofReal_zero,zero_pow two_ne_zero,mul_zero,zero_mul,zero_add,
    exp_zero,one_mul]
  unfold jacobiTheta₂ jacobiTheta
  apply tsum_congr
  intro n
  unfold jacobiTheta₂_term
  symm
  rw [exp_eq_exp_iff_exists_int]
  have h : ∃ k : ℤ, n^2-n = 2*k := by
    rcases Int.even_or_odd n with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨2*j^2-j, by rw [hj]; ring⟩
    · exact ⟨2*j^2+j, by rw [hj]; ring⟩
  obtain ⟨k,hk⟩ := h
  have hc := congrArg (fun m : ℤ => (m:ℂ)) hk
  push_cast at hc ⊢
  refine ⟨k, ?_⟩
  linear_combination (π:ℂ)*I*hc

theorem charTheta_S (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    charTheta 0 a (-1/z)^4 = -z^2 * charTheta a 0 z ^ 4 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h : ((-I*z) ^ (1/2:ℂ))^4 = -z^2 := by
    rw [← cpow_mul_nat]
    norm_num
    linear_combination z^2 * Complex.I_sq
  rw [charTheta_inversion a hn, div_pow,h,mul_div_cancel₀]
  exact neg_ne_zero.mpr (pow_ne_zero _ hn)

theorem theta_three_S {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1/z)^4 = -z^2 * jacobiTheta z^4 := by
  simpa only [charTheta_zero] using charTheta_S 0 hz

theorem theta_four_S {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1/z+1)^4 = z^2 * (jacobiTheta (z+1)^4 - jacobiTheta z^4) := by
  rw [← charTheta_four,charTheta_S _ hz,charTheta_half,jacobi_identity hz]
  ring

end Goldberg.Node
