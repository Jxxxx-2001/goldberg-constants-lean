import Goldberg.DerivativeBounds.NodeAlpha
import Goldberg.DerivativeBounds.NodeCenters

/-! Rational enclosures of the exponent and multiplier at both nonreal fifth roots. -/
noncomputable section
namespace Goldberg.Node
open Real
open Complex (I)

def X (j : ℕ) := -(π*√6)/cosh (v j)
def Yarg (j : ℕ) := π*(√6*tanh (v j)-1)
def Tval (j : ℕ) : ℂ := ((arcosh 5 * √6 : ℝ):ℂ) / (1+I*sinh (v j))
def τval (j : ℕ) : ℂ := 3 + (√6:ℝ)*((tanh (v j):ℂ) + I/cosh (v j))

theorem norm_denom (x : ℝ) : 1 ≤ ‖1+I*x‖ := by
  simpa using Complex.re_le_norm (1+I*x)

theorem alpha_mul : 5.61528786052 ≤ arcosh 5 * √6 ∧ arcosh 5 * √6 ≤ 5.61528786072 := by
  obtain ⟨ha,hb⟩ := alpha_precise
  obtain ⟨hc,hd⟩ := root_six
  constructor
  · refine le_trans (b := 2.29243166956*2.449489742783) (by norm_num) ?_
    gcongr
  · refine le_trans (b := 2.29243166957*2.449489742784) ?_ (by norm_num)
    gcongr

private theorem pi_bounds : 3.141592653589 ≤ π ∧ π ≤ 3.141592653590 :=
  ⟨by linarith [pi_gt_d20], by linarith [pi_lt_d20]⟩

theorem hyp_a : (1.05098905134 ≤ sinh (v 1) ∧ sinh (v 1) ≤ 1.05098905136) ∧
    (1.45071636994 ≤ cosh (v 1) ∧ cosh (v 1) ≤ 1.45071636997) := by
  obtain ⟨ha,hb⟩ := exp_v_a
  have h : 0.39972731860 ≤ exp (-(v 1)) ∧ exp (-(v 1)) ≤ 0.39972731861 := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _),
      inv_le_comm₀ (exp_pos _) (by norm_num)]
    constructor <;> linarith
  rw [Real.sinh_eq,Real.cosh_eq]
  constructor <;> constructor <;> linarith [h.1,h.2]

theorem xy_a : (-5.304482078 ≤ X 1 ∧ X 1 ≤ -5.304482072) ∧
    (2.433359928 ≤ Yarg 1 ∧ Yarg 1 ≤ 2.433359934) := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hyp_a
  obtain ⟨he,hf⟩ := root_six
  obtain ⟨hg,hh⟩ := pi_bounds
  have hi : 0.72446211615 ≤ tanh (v 1) ∧ tanh (v 1) ≤ 0.72446211620 := by
    rw [tanh_eq_sinh_div_cosh,le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _)]
    constructor <;> linarith
  have hp : 0 ≤ tanh (v 1) := by linarith [hi.1]
  unfold X Yarg
  constructor
  · rw [le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _)]
    have h1 := mul_le_mul hg he (by norm_num) pi_pos.le
    have h2 := mul_le_mul hh hf (sqrt_nonneg _) (by norm_num)
    constructor <;> linarith
  · have h1 := mul_le_mul he hi.1 (by norm_num) (sqrt_nonneg _)
    have h2 := mul_le_mul hf hi.2 hp (by norm_num)
    have h3 := mul_le_mul hg (sub_le_sub h1 (le_refl (1:ℝ))) (by norm_num) pi_pos.le
    have h4 := mul_le_mul hh (sub_le_sub h2 (le_refl (1:ℝ))) (by linarith) (by norm_num)
    constructor <;> linarith

theorem T_a : ‖Tval 1 - Ta‖ ≤ 0.00000001 := by
  obtain ⟨ha,hb⟩ := (hyp_a).1
  obtain ⟨hc,hd⟩ := alpha_mul
  let w := 1+I*sinh (v 1)
  have h : 1 ≤ ‖w‖ := norm_denom _
  have he : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have eq : (Tval 1 - Ta) * w = ((arcosh 5*√6:ℝ):ℂ) - Ta*w := by
    rw [sub_mul]
    exact congrArg (fun z => z - Ta*w) (div_mul_cancel₀ _ he)
  apply le_trans (le_mul_of_one_le_right (norm_nonneg _) h)
  rw [← norm_mul,eq]
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  norm_num [w,Ta,Complex.mul_re,Complex.mul_im,-Complex.ofReal_sinh]
  rw [show (1/100000000:ℝ) = 0.000000005+0.000000005 by norm_num]
  apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith

theorem hyp_b : (3.04937404286 ≤ sinh (v 2) ∧ sinh (v 2) ≤ 3.04937404288) ∧
    (3.20915597210 ≤ cosh (v 2) ∧ cosh (v 2) ≤ 3.20915597213) := by
  obtain ⟨ha,hb⟩ := exp_v_b
  have h : 0.15978192923 ≤ exp (-(v 2)) ∧ exp (-(v 2)) ≤ 0.15978192925 := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _),
      inv_le_comm₀ (exp_pos _) (by norm_num)]
    constructor <;> linarith
  rw [Real.sinh_eq,Real.cosh_eq]
  constructor <;> constructor <;> linarith [h.1,h.2]

theorem xy_b : (-2.397919907 ≤ X 2 ∧ X 2 ≤ -2.397919901) ∧
    (4.170562056 ≤ Yarg 2 ∧ Yarg 2 ≤ 4.170562062) := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hyp_b
  obtain ⟨he,hf⟩ := root_six
  obtain ⟨hg,hh⟩ := pi_bounds
  have hi : 0.95021060656 ≤ tanh (v 2) ∧ tanh (v 2) ≤ 0.95021060661 := by
    rw [tanh_eq_sinh_div_cosh,le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _)]
    constructor <;> linarith
  have hp : 0 ≤ tanh (v 2) := by linarith [hi.1]
  unfold X Yarg
  constructor
  · rw [le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _)]
    have h1 := mul_le_mul hg he (by norm_num) pi_pos.le
    have h2 := mul_le_mul hh hf (sqrt_nonneg _) (by norm_num)
    constructor <;> linarith
  · have h1 := mul_le_mul he hi.1 (by norm_num) (sqrt_nonneg _)
    have h2 := mul_le_mul hf hi.2 hp (by norm_num)
    have h3 := mul_le_mul hg (sub_le_sub h1 (le_refl (1:ℝ))) (by norm_num) pi_pos.le
    have h4 := mul_le_mul hh (sub_le_sub h2 (le_refl (1:ℝ))) (by linarith) (by norm_num)
    constructor <;> linarith

theorem T_b : ‖Tval 2 - Tb‖ ≤ 0.00000001 := by
  obtain ⟨ha,hb⟩ := (hyp_b).1
  obtain ⟨hc,hd⟩ := alpha_mul
  let w := 1+I*sinh (v 2)
  have h : 1 ≤ ‖w‖ := norm_denom _
  have he : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have eq : (Tval 2 - Tb) * w = ((arcosh 5*√6:ℝ):ℂ) - Tb*w := by
    rw [sub_mul]
    exact congrArg (fun z => z - Tb*w) (div_mul_cancel₀ _ he)
  apply le_trans (le_mul_of_one_le_right (norm_nonneg _) h)
  rw [← norm_mul,eq]
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  norm_num [w,Tb,Complex.mul_re,Complex.mul_im,-Complex.ofReal_sinh]
  rw [show (1/100000000:ℝ) = 0.000000005+0.000000005 by norm_num]
  apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith

end Goldberg.Node
