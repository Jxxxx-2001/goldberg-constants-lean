import Goldberg.Monodromy.TraceNumeric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Quantitative enclosures of the two genuine logarithmic band widths.
All bounds below are on real functions; no numerical oracle is used. -/
noncomputable section
namespace Goldberg
open Real
namespace Band
private def p (x : ℝ) := ∑ j ∈ Finset.range 10, (x/4)^j / j.factorial
private def e (x : ℝ) := (x/4)^10 * (11 / (3628800 * 10))

private theorem quarter {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4) :
    p x - e x ≤ exp (x/4) ∧ exp (x/4) ≤ p x + e x := by
  have hq : 0 ≤ x/4 := by linarith
  have hb := exp_bound (show |x/4| ≤ 1 by rw [abs_of_nonneg hq]; linarith)
    (by decide : 0 < 10)
  rw [abs_of_nonneg hq] at hb
  have h : |exp (x/4) - p x| ≤ e x := by
    unfold p e
    norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.succ_eq_add_one] at hb
    convert hb using 1; norm_num
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private theorem four (x : ℝ) : exp x = exp (x/4)^4 := by
  rw [← exp_nat_mul]
  norm_num
  ring_nf

private theorem upper {x b : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4)
    (h : (p x + e x)^4 ≤ b) : exp x ≤ b := by
  rw [four]
  exact (pow_le_pow_left₀ (exp_pos _).le (quarter hl hu).2 4).trans h

private theorem lower {x b : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4)
    (h0 : 0 ≤ p x - e x) (h : b ≤ (p x - e x)^4) : b ≤ exp x := by
  rw [four]
  exact h.trans (pow_le_pow_left₀ h0 (quarter hl hu).1 4)

set_option maxHeartbeats 1000000

theorem arcosh_three : 1.762745 ≤ arcosh 3 ∧ arcosh 3 ≤ 1.76275 := by
  rw [← exp_le_exp, ← exp_le_exp (x := arcosh 3),exp_arcosh (by norm_num : (1:ℝ) ≤ 3)]
  constructor
  · refine (upper (b := 5.82842) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])).trans ?_
    have h : 2.82842 ≤ √((3:ℝ)^2 - 1) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  · refine le_trans ?_ (lower (b := 5.82844) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial]))
    have h : √((3:ℝ)^2 - 1) ≤ 2.82844 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith

theorem arcosh_five : 2.29243 ≤ arcosh 5 ∧ arcosh 5 ≤ 2.29244 := by
  rw [← exp_le_exp, ← exp_le_exp (x := arcosh 5),exp_arcosh (by norm_num : (1:ℝ) ≤ 5)]
  constructor
  · refine (upper (b := 9.89897) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])).trans ?_
    have h : 4.89897 ≤ √((5:ℝ)^2 - 1) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  · refine le_trans ?_ (lower (b := 9.899) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial]))
    have h : √((5:ℝ)^2 - 1) ≤ 4.899 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith

theorem log_outer : -3.66909 ≤ log 0.0255 ∧ log 0.0255 ≤ -3.66907 := by
  have h : -log 0.0255 = log 0.0255⁻¹ := (log_inv _).symm
  have h1 : 3.66907 ≤ -log 0.0255 := by
    rw [h, ← exp_le_exp, exp_log (by norm_num : (0:ℝ) < 0.0255⁻¹)]
    exact upper (by norm_num) (by norm_num) (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
  have h2 : -log 0.0255 ≤ 3.66909 := by
    rw [h, ← exp_le_exp, exp_log (by norm_num : (0:ℝ) < 0.0255⁻¹)]
    exact lower (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
  constructor <;> linarith

theorem width_eq (K : ℝ) : log (0.0255 / innerRadius K) = log 0.0255 + π^2 / arcosh K := by
  unfold innerRadius
  rw [log_div (by norm_num) (exp_pos _).ne',log_exp,sub_neg_eq_add]

theorem width_three : 1.929 ≤ log (0.0255 / innerRadius 3) ∧
    log (0.0255 / innerRadius 3) ≤ 1.930 := by
  rw [width_eq]
  obtain ⟨ha,hb⟩ := arcosh_three
  have hp : 0 < arcosh 3 := by linarith
  have hl : 5.59897 ≤ π^2 / arcosh 3 := by
    rw [le_div_iff₀ hp]
    nlinarith [pi_gt_d6]
  have hu : π^2 / arcosh 3 ≤ 5.599 := by
    rw [div_le_iff₀ hp]
    nlinarith [pi_lt_d6,pi_pos]
  constructor <;> linarith [log_outer.1, log_outer.2]

theorem width_five : 0.636 ≤ log (0.0255 / innerRadius 5) ∧
    log (0.0255 / innerRadius 5) ≤ 0.637 := by
  rw [width_eq]
  obtain ⟨ha,hb⟩ := arcosh_five
  have hp : 0 < arcosh 5 := by linarith
  have hl : 4.30528 ≤ π^2 / arcosh 5 := by
    rw [le_div_iff₀ hp]
    nlinarith [pi_gt_d6]
  have hu : π^2 / arcosh 5 ≤ 4.30531 := by
    rw [div_le_iff₀ hp]
    nlinarith [pi_lt_d6,pi_pos]
  constructor <;> linarith [log_outer.1, log_outer.2]
private theorem sigma_eq {K : ℝ} :
    √(innerRadius K) = (exp ((π^2 / arcosh K)/2))⁻¹ := by
  rw [← exp_neg]
  rw [← Real.sqrt_sq (exp_pos (-(π^2 / arcosh K / 2))).le]
  congr 1
  rw [sq,← exp_add]
  unfold innerRadius
  congr 1
  ring

theorem sigma_three : 0.06084 ≤ √(innerRadius 3) ∧ √(innerRadius 3) ≤ 0.06085 := by
  rw [sigma_eq]
  obtain ⟨ha,hb⟩ := arcosh_three
  have hp : 0 < arcosh 3 := by linarith
  have hl : 5.59897 ≤ π^2 / arcosh 3 := by
    rw [le_div_iff₀ hp]
    nlinarith [pi_gt_d6]
  have hu : π^2 / arcosh 3 ≤ 5.599 := by
    rw [div_le_iff₀ hp]
    nlinarith [pi_lt_d6,pi_pos]
  constructor
  · rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact (exp_le_exp.mpr (show _ ≤ (2.7995:ℝ) by linarith)).trans
      (upper (by norm_num) (by norm_num) (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial]))
  · rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (lower (x := 2.79948) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])) (exp_le_exp.mpr (by linarith))

theorem sigma_five : 0.11617 ≤ √(innerRadius 5) ∧ √(innerRadius 5) ≤ 0.11618 := by
  rw [sigma_eq]
  obtain ⟨ha,hb⟩ := arcosh_five
  have hp : 0 < arcosh 5 := by linarith
  have hl : 4.30528 ≤ π^2 / arcosh 5 := by
    rw [le_div_iff₀ hp]
    nlinarith [pi_gt_d6]
  have hu : π^2 / arcosh 5 ≤ 4.30531 := by
    rw [div_le_iff₀ hp]
    nlinarith [pi_lt_d6,pi_pos]
  constructor
  · rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact (exp_le_exp.mpr (show _ ≤ (2.152655:ℝ) by linarith)).trans
      (upper (by norm_num) (by norm_num) (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial]))
  · rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (lower (x := 2.15264) (by norm_num) (by norm_num)
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [p,e,Finset.sum_range_succ,Nat.factorial])) (exp_le_exp.mpr (by linarith))

end Band
end Goldberg
