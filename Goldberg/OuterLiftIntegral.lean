import Goldberg.OuterLiftBarrier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Compute the central integral and a linear lower bound for any gap. -/
noncomputable section
namespace Goldberg.Outer
open Set Real MeasureTheory
set_option maxHeartbeats 800000

theorem middle_integral : (∫ y in (-1:ℝ)..1, middle y) = 0.4 := by
  unfold middle
  rw [intervalIntegral.integral_add,intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub,intervalIntegral.integral_sub,
    integral_pow,integral_pow,intervalIntegral.integral_const]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem integrate_middle {U : ℝ → ℝ} (hU : Continuous U)
    {t h : ℝ} (hh : 0 < h) (hb : ∀ y, |y| ≤ 1 → 0.96 * h * middle y ≤ U (t + h*y)) :
    0.384*h^2 ≤ ∫ y in t-h..t+h, U y := by
  have hm : Continuous middle := by unfold middle; fun_prop
  have hu : Continuous (fun y => U (t + h*y)) := by fun_prop
  have h' := intervalIntegral.integral_mono_on (μ:=volume)
    (by norm_num : (-1:ℝ) ≤ 1) ((continuous_const.mul hm).intervalIntegrable _ _)
    (hu.intervalIntegrable _ _) (fun y hy => hb y (abs_le.mpr hy))
  simp only [Pi.mul_apply] at h'
  rw [intervalIntegral.integral_const_mul,middle_integral,
    intervalIntegral.integral_comp_mul_left (fun y => U (t+y)) hh.ne',
    intervalIntegral.integral_comp_add_left,smul_eq_mul,mul_neg_one,mul_one,
    ←sub_eq_add_neg,←div_eq_inv_mul,le_div_iff₀ hh] at h'
  linarith

/-- The affine minorant at the equal spacing point remains valid after capping
the half-width at 2. This avoids taking limits at the ends of a slit. -/
def gain (x : ℝ) := 0.384 * 0.997^2 * (π/7*x - (π/7)^2)

theorem gain_le {a : ℝ} (ha : a ≤ π) :
    gain (2*a) ≤ 0.384 * (min (0.997*a) 2)^2 := by
  unfold gain
  rcases le_total (0.997*a) 2 with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (a - π/7)]
  · rw [min_eq_right h]
    have hp : π^2 < 10 := by nlinarith [pi_lt_d2,pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left ha pi_pos.le]

theorem gap_integral {U : ℝ → ℝ} (hU : Continuous U) (hp : ∀ y, 0 ≤ U y)
    {x y : ℝ} (hxy : x ≤ y) (hm : y-x ≤ 2*π)
    (hb : ∀ t h : ℝ, 0 < h → h ≤ 2 → x < t-h → t+h < y →
      ∀ u : ℝ, |u| ≤ 1 → 0.96*h*middle u ≤ U (t + h*u)) :
    gain (y-x) ≤ ∫ u in x..y, U u := by
  rcases hxy.eq_or_lt with h|h
  · subst y
    rw [intervalIntegral.integral_same,sub_self,gain,mul_zero,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (sq_nonneg _))
  let a := (y-x)/2
  let t := (x+y)/2
  let d := min (0.997*a) 2
  have ha : 0 < a := by unfold a; linarith
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd' : d ≤ 0.997*a := min_le_left _ _
  have hl : x < t-d := by unfold t; unfold a at hd'; linarith
  have hr : t+d < y := by unfold t; unfold a at hd'; linarith
  have hg := gain_le (show a ≤ π by unfold a; linarith)
  rw [show 2*a = y-x by unfold a; ring] at hg
  exact hg.trans ((integrate_middle hU hd (hb t d hd (min_le_right _ _) hl hr)).trans
    (intervalIntegral.integral_mono_interval hl.le (by linarith) hr.le
      (Filter.Eventually.of_forall hp) (hU.intervalIntegrable _ _)))

end Goldberg.Outer
