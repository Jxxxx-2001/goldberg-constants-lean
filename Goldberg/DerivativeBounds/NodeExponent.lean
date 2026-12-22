import Goldberg.DerivativeBounds.NodeExpPolynomial
import Goldberg.DerivativeBounds.NodeThetaSeries

/-! Certified complex exponential at the two sample nodes. Scale the
argument by 1/8, then propagate the small displacement and Taylor error
through the eighth power. -/
noncomputable section
namespace Goldberg.Node
open Complex

private theorem pow8_error {z w : ℂ} (hw : ‖w‖ ≤ 0.79) (hz : ‖z-w‖ ≤ 0.0000000025) :
    ‖z^8 - w^8‖ ≤ 0.000000009 := by
  have h₁ : ‖z‖ ≤ 0.8 := by linarith [norm_sub_norm_le z w]
  have h₂ : ‖w‖ ≤ 0.8 := by linarith
  have h₃ := fourth_error hz h₁ h₂
  rw [show z^8-w^8=(z^4-w^4)*(z^4+w^4) by ring, norm_mul]
  have h₄ : ‖z^4 + w^4‖ ≤ 0.8^4 + 0.8^4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    gcongr
  exact (mul_le_mul h₃ h₄ (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem exp12_error {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖exp u - exp12 u‖ ≤ 0.0000000004 := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) hu 13
  have he := Complex.exp_bound' (x := u) (n := 13) (by norm_num; linarith)
  refine he.trans ?_
  norm_num [Nat.factorial]
  linarith

theorem exp_shift {z u : ℂ} (hu : u.re ≤ 0) (hz : ‖z-u‖ ≤ 0.000000001) :
    ‖exp z - exp u‖ ≤ 0.000000002 := by
  rw [show exp z - exp u = exp u * (exp (z-u) - 1) by
    rw [mul_sub,← exp_add,show u+(z-u)=z by ring,mul_one], norm_mul]
  have hm : ‖exp u‖ ≤ 1 := by rwa [norm_exp,Real.exp_le_one_iff]
  refine (mul_le_mul hm (norm_exp_sub_one_le (by linarith : ‖z-u‖ ≤ 1))
    (norm_nonneg _) zero_le_one).trans ?_
  linarith

theorem exp_approx {z u w q : ℂ} (hu : ‖u‖ ≤ 1) (hre : u.re ≤ 0)
    (hw : ‖w‖ ≤ 0.79) (hz : ‖z/8-u‖ ≤ 0.000000001)
    (hp : ‖exp12 u - w‖ ≤ 0.0000000001) (hq : ‖w^8 - q‖ ≤ 0.0000000001) :
    ‖exp z - q‖ ≤ 0.00000001 := by
  have hs : ‖exp (z/8) - w‖ ≤ 0.0000000025 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (exp u) _).trans ?_
    refine (add_le_add (exp_shift hre hz)
      (norm_sub_le_norm_sub_add_norm_sub _ (exp12 u) _)).trans ?_
    linarith [exp12_error hu]
  have h := pow8_error hw hs
  rw [← exp_nat_mul,show ((8:ℕ):ℂ)*(z/8) = z by push_cast; ring] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w^8) _).trans ((add_le_add h hq).trans
    (by norm_num))

theorem exp_a {x y : ℝ} (hx : -5.304482078 ≤ x ∧ x ≤ -5.304482072)
    (hy : 2.433359928 ≤ y ∧ y ≤ 2.433359934) :
    ‖exp ((x:ℂ)+y*I) - qa‖ ≤ 0.00000001 := by
  refine exp_approx ?_ ?_ ?_ ?_ exp12_a wa_power
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [ua]
  · norm_num [ua]
  · have h : ‖wa‖^2 ≤ (0.79:ℝ)^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      norm_num [wa]
    nlinarith
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [div_eq_mul_inv, show (8:ℂ)⁻¹ = ((8:ℝ)⁻¹:ℝ) by norm_num]
    simp only [sub_re,sub_im,re_mul_ofReal,im_mul_ofReal,add_re,add_im,
      mul_I_re,mul_I_im,ofReal_re,ofReal_im,ua]
    refine le_trans (b := (0.0000000005:ℝ) + 0.0000000005) ?_ (by norm_num)
    apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith

theorem exp_b {x y : ℝ} (hx : -2.397919907 ≤ x ∧ x ≤ -2.397919901)
    (hy : 4.170562056 ≤ y ∧ y ≤ 4.170562062) :
    ‖exp ((x:ℂ)+y*I) - qb‖ ≤ 0.00000001 := by
  refine exp_approx ?_ ?_ ?_ ?_ exp12_b wb_power
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [ub]
  · norm_num [ub]
  · have h : ‖wb‖^2 ≤ (0.79:ℝ)^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      norm_num [wb]
    nlinarith
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [div_eq_mul_inv, show (8:ℂ)⁻¹ = ((8:ℝ)⁻¹:ℝ) by norm_num]
    simp only [sub_re,sub_im,re_mul_ofReal,im_mul_ofReal,add_re,add_im,
      mul_I_re,mul_I_im,ofReal_re,ofReal_im,ub]
    refine le_trans (b := (0.0000000005:ℝ) + 0.0000000005) ?_ (by norm_num)
    apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith

end Goldberg.Node
