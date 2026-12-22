import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Goldberg
open Real
def innerRadius (K : ℝ) := exp (-(π^2 / arcosh K))

private theorem exp_part {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    exp (n+x) ≤ 2.718282 ^ n * ((∑ m ∈ Finset.range 6, x ^ m / m.factorial) +
      x ^ 6 * 7 / 4320) := by
  rw [exp_add, ← mul_one (n : ℝ), exp_nat_mul]
  have h := exp_bound' hx hx' (by decide : 0 < 6)
  norm_num [Nat.factorial] at h
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _) h
    (exp_pos _).le (by positivity)

theorem radius_test {x : ℝ} (hx : x ≤ 3.667) : 0.0255 < exp (-x) := by
  have hh : exp 3.667 < 1 / 0.0255 := by
    rw [show (3.667:ℝ) = (↑(3:ℕ):ℝ)+0.667 by norm_num]
    exact (exp_part (x := 0.667) (by norm_num) (by norm_num) 3).trans_lt
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _)]
  simpa [one_div] using (exp_le_exp.mpr hx).trans_lt hh

theorem seven_cut : 0.0255 < innerRadius 7 * exp (3*π/112) := by
  have he : exp 2.632 < 13.92 := by
    rw [show (2.632:ℝ) = (↑(2:ℕ):ℝ)+0.632 by norm_num]
    exact (exp_part (x := 0.632) (by norm_num) (by norm_num) 2).trans_lt
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  have ha : 2.632 ≤ arcosh 7 := by
    rw [← exp_le_exp, exp_arcosh (by norm_num : (1:ℝ) ≤ 7)]
    have h : 6.92 ≤ √((7:ℝ)^2-1) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  unfold innerRadius
  rw [← exp_add, show -(π^2 / arcosh 7) + 3*π/112 = -(π^2 / arcosh 7 - 3*π/112) by ring]
  apply radius_test
  have hb : π^2 / arcosh 7 ≤ 3.7505 := by
    apply (div_le_iff₀ (by linarith : 0 < arcosh 7)).mpr
    nlinarith [pi_lt_d4,pi_pos]
  linarith [pi_gt_d2]
end Goldberg
