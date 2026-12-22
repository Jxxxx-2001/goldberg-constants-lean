import Goldberg.DerivativeBounds.NodeGamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Elementary trigonometric enclosures of the angles entering the
coefficient estimates on the two displaced circles. -/
noncomputable section
namespace Goldberg.Node
open Annular Real

set_option maxHeartbeats 600000 in
theorem log_seven : 0.35667 ≤ -log 0.7 ∧ -log 0.7 ≤ 0.35668 := by
  rw [← log_inv,← exp_le_exp,← exp_le_exp (x := log _),exp_log (by norm_num : (0:ℝ) < 0.7⁻¹)]
  constructor
  · refine (Cert.exp_upper_real _ (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem alpha_two : 1.762745 ≤ arcosh (K 2) ∧ arcosh (K 2) ≤ 1.76275 := by
  rw [show K 2 = 3 by norm_num [K]]
  exact Band.arcosh_three

theorem alpha_three : 2.29243 ≤ arcosh (K 3) ∧ arcosh (K 3) ≤ 2.29244 := by
  rw [show K 3 = 5 by norm_num [K]]
  exact Band.arcosh_five

theorem d_two : 1.41421 ≤ d 2 ∧ d 2 ≤ 1.41422 := by
  unfold d
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩

theorem gamma_two : 0.20012 ≤ gamma 2 ∧ gamma 2 ≤ 0.20014 := by
  obtain ⟨ha,hb⟩ := alpha_two
  obtain ⟨hl,hu⟩ := log_seven
  have h₁ := mul_le_mul ha hl (by norm_num) (by linarith)
  have h₂ := mul_le_mul hb hu (by linarith) (by norm_num)
  rw [gamma,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

theorem trig_two : 0.19878 ≤ sin (gamma 2) ∧ 0.97997 ≤ cos (gamma 2) := by
  obtain ⟨ha,hb⟩ := gamma_two
  have hp : 0 ≤ gamma 2 := by linarith
  have hs := sin_bound (show |gamma 2| ≤ 1 by rw [abs_of_nonneg hp]; linarith)
  rw [abs_of_nonneg hp,abs_le] at hs
  constructor
  · linarith [pow_le_pow_left₀ hp hb 3,pow_le_pow_left₀ hp hb 5]
  · linarith [one_sub_sq_div_two_le_cos (x := gamma 2),pow_le_pow_left₀ hp hb 2]

theorem d_three : 2.44948 ≤ d 3 ∧ d 3 ≤ 2.44950 := by
  unfold d
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩

theorem gamma_three : 0.26025 ≤ gamma 3 ∧ gamma 3 ≤ 0.26028 := by
  obtain ⟨ha,hb⟩ := alpha_three
  obtain ⟨hl,hu⟩ := log_seven
  have h₁ := mul_le_mul ha hl (by norm_num) (by linarith)
  have h₂ := mul_le_mul hb hu (by linarith) (by norm_num)
  rw [gamma,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

theorem trig_three : 0.25729 ≤ sin (gamma 3) ∧ 0.96612 ≤ cos (gamma 3) := by
  obtain ⟨ha,hb⟩ := gamma_three
  have hp : 0 ≤ gamma 3 := by linarith
  have hs := sin_bound (show |gamma 3| ≤ 1 by rw [abs_of_nonneg hp]; linarith)
  rw [abs_of_nonneg hp,abs_le] at hs
  constructor
  · linarith [pow_le_pow_left₀ hp hb 3,pow_le_pow_left₀ hp hb 5]
  · linarith [one_sub_sq_div_two_le_cos (x := gamma 3),pow_le_pow_left₀ hp hb 2]

theorem sin_gamma {p : ℕ} (hp : p = 2 ∨ p = 3) : 0 < sin (gamma p) := by
  rcases hp with rfl|rfl
  · linarith [trig_two.1]
  · linarith [trig_three.1]

theorem cos_gamma {p : ℕ} (hp : p = 2 ∨ p = 3) : 0 < cos (gamma p) := by
  rcases hp with rfl|rfl
  · linarith [trig_two.2]
  · linarith [trig_three.2]

theorem gamma_small : d 3 * sin (gamma 3) ≤ cos (gamma 3) := by
  have hu := (sin_le (show 0 ≤ gamma 3 by linarith [gamma_three.1])).trans gamma_three.2
  exact (mul_le_mul d_three.2 hu (by linarith [trig_three.1]) (by norm_num)).trans
    (le_trans (by norm_num) trig_three.2)

end Goldberg.Node
