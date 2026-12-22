import Goldberg.DerivativeBounds.NodeThetaSeries
import Goldberg.DerivativeBounds.CoreRealExp
import Goldberg.Definitions.BandConstants

/-! A certified enclosure of the central theta value for the two-node estimate. -/
noncomputable section
namespace Goldberg.Node
open Real
open Complex (I)

def y₀ : ℝ := arcosh 3 * √2 / 2 * (jacobiTheta I).re^4

set_option maxHeartbeats 800000 in
theorem exp_pi_half : 4.810475 ≤ exp (π/2) ∧ exp (π/2) ≤ 4.810479 := by
  constructor
  · refine le_trans ?_ (exp_le_exp.mpr (show (1.570796:ℝ) ≤ π/2 by linarith [pi_gt_d6]))
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · refine (exp_le_exp.mpr (show π/2 ≤ (1.5707965:ℝ) by linarith [pi_lt_d6])).trans ?_
    refine (Cert.exp_upper_real _ (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_neg_pi : 0.0432138 ≤ exp (-π) ∧ exp (-π) ≤ 0.043214 := by
  rw [exp_neg,show exp π = exp (π/2)^2 by rw [sq,← exp_add,add_halves]]
  obtain ⟨hl,hu⟩ := exp_pi_half
  constructor
  · rw [le_inv_comm₀ (by norm_num) (by positivity)]
    exact (pow_le_pow_left₀ (exp_pos _).le hu 2).trans (by norm_num)
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 2)

theorem theta_I_re : 1.086434 ≤ (jacobiTheta I).re ∧ (jacobiTheta I).re ≤ 1.086436 := by
  obtain ⟨hl,hu⟩ := exp_neg_pi
  have hs := theta_approx (τ := I) (q := exp (-π)) (by simp) (by
    rw [mul_assoc,Complex.I_mul_I,mul_neg_one,Complex.ofReal_exp,Complex.ofReal_neg])
    (by rw [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]; linarith)
  have hr := (Complex.abs_re_le_norm _).trans hs
  have hq (x : ℝ) : (approxTheta (x : ℂ)).re = 1 + 2*(x+x^4+x^9) := by
    unfold approxTheta
    norm_cast
  rw [Complex.sub_re,hq,abs_le] at hr
  have hlo : 1 + 2*((0.0432138:ℝ)+0.0432138^4+0.0432138^9) ≤
      1 + 2*(exp (-π) + exp (-π)^4 + exp (-π)^9) := by gcongr
  have hhi : 1 + 2*(exp (-π) + exp (-π)^4 + exp (-π)^9) ≤
      1 + 2*((0.043214:ℝ)+0.043214^4+0.043214^9) := by gcongr
  constructor <;> linarith

theorem y₀_bounds : 1.7365 ≤ y₀ ∧ y₀ ≤ 1.7366 := by
  obtain ⟨ha,hb⟩ := Band.arcosh_three
  obtain ⟨hc,hd⟩ := theta_I_re
  have he : 1.414213 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hf : √2 ≤ 1.414214 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : 0 ≤ arcosh 3 := by linarith
  have hq : 0 ≤ (jacobiTheta I).re := by linarith
  unfold y₀
  constructor
  · refine le_trans (b := (1.762745:ℝ) * 1.414213 / 2 * 1.086434^4) (by norm_num) ?_
    gcongr
  · refine le_trans (b := (1.76275:ℝ) * 1.414214 / 2 * 1.086436^4) ?_ (by norm_num)
    gcongr

end Goldberg.Node
