import Goldberg.Covering.BarrierRealCompare
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! An explicit analytic potential on the marked upper half disk.
Its real part equals 1 on the two outer real intervals and 0 between the marks.
The potential takes real values on the unit semicircle, so its pullback
reflects holomorphically through a chart sending a real edge to that arc. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set
set_option maxHeartbeats 800000

def N (μ : ℝ) (z : ℂ) := (z-μ)*(1+μ*z)
def D (μ : ℝ) (z : ℂ) := (z+μ)*(1-μ*z)
def rotated (μ : ℝ) (z : ℂ) := -I * (N μ z / D μ z)
def potential (μ : ℝ) (z : ℂ) : ℂ :=
  1/2 + I * Complex.log (rotated μ z) / (Real.pi : ℂ)

structure Regular (μ : ℝ) (z : ℂ) : Prop where
  den : D μ z ≠ 0
  cut : rotated μ z ∈ slitPlane
  right : 0 ≤ (rotated μ z).re

variable {μ : ℝ} {z : ℂ}

private theorem cross (μ : ℝ) (z : ℂ) :
    (N μ z).im * (D μ z).re - (N μ z).re * (D μ z).im =
      2*μ*(1-μ^2)*(1+normSq z)*z.im := by
  simp only [N,D,mul_re,mul_im,sub_re,sub_im,add_re,add_im,one_re,one_im,ofReal_re,
    ofReal_im,normSq_apply]
  ring

private theorem along (μ : ℝ) (hz : z.im = 0) :
    (N μ z).re * (D μ z).re + (N μ z).im * (D μ z).im =
      (z.re^2 - μ^2) * (1 - μ^2*z.re^2) := by
  simp only [N,D,mul_re,mul_im,sub_re,sub_im,add_re,add_im,one_re,one_im,ofReal_re,
    ofReal_im,hz]
  ring

theorem rotated_re (μ : ℝ) (z : ℂ) :
    (rotated μ z).re = 2*μ*(1-μ^2)*(1+normSq z)*z.im / normSq (D μ z) := by
  rw [rotated,neg_mul,neg_re,I_mul_re,neg_neg,div_im,← sub_div,cross]

theorem rotated_real_im (μ : ℝ) (hz : z.im = 0) :
    (rotated μ z).im = -((z.re^2 - μ^2)*(1 - μ^2*z.re^2) / normSq (D μ z)) := by
  rw [rotated,neg_mul,neg_im,I_mul_im,div_re,← add_div,along μ hz]

theorem regular_upper (hp : 0 < μ) (hm : μ < 1) (hz : 0 < z.im) : Regular μ z := by
  have h₁ : 0 < 1 - μ^2 := by nlinarith
  have h₂ : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  have h : 0 < 2*μ*(1-μ^2)*(1+normSq z)*z.im := by positivity
  have hn : D μ z ≠ 0 := by
    rw [← cross] at h
    intro he
    simp [he] at h
  have hr : 0 < (rotated μ z).re := by
    rw [rotated_re]
    exact div_pos h (normSq_pos.mpr hn)
  exact ⟨hn,Or.inl hr,hr.le⟩

private theorem one_sub_pos (hp : 0 < μ) (hm : μ < 1) (hb : |z.re| ≤ 1) :
    0 < 1 - μ^2*z.re^2 := by
  have hs : z.re^2 ≤ 1 := by nlinarith [abs_le.mp hb |>.1,abs_le.mp hb |>.2]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg μ)]

theorem regular_real (hp : 0 < μ) (hm : μ < 1) (hz : z.im = 0)
    (hb : |z.re| ≤ 1) (hne : |z.re| ≠ μ) : Regular μ z := by
  have ha : z.re^2 - μ^2 ≠ 0 := sub_ne_zero.mpr fun he =>
    hne ((sq_eq_sq₀ (abs_nonneg _) hp.le).mp ((sq_abs z.re).trans he))
  have hu := one_sub_pos hp hm hb
  have hd : (z.re^2 - μ^2)*(1 - μ^2*z.re^2) ≠ 0 := mul_ne_zero ha hu.ne'
  have hn : D μ z ≠ 0 := by
    rw [← along μ hz] at hd
    intro he
    simp [he] at hd
  refine ⟨hn,Or.inr ?_,?_⟩
  · rw [rotated_real_im μ hz]
    exact neg_ne_zero.mpr (div_ne_zero hd (normSq_pos.mpr hn).ne')
  · simp [rotated_re,hz]

theorem Regular.analytic (h : Regular μ z) : AnalyticAt ℂ (potential μ) z := by
  have hn : AnalyticAt ℂ (N μ) z :=
    (analyticAt_id.sub (analyticAt_const (v := (μ:ℂ)))).mul
      ((analyticAt_const (v := (1:ℂ))).add
        ((analyticAt_const (v := (μ:ℂ))).mul analyticAt_id))
  have hd : AnalyticAt ℂ (D μ) z :=
    (analyticAt_id.add (analyticAt_const (v := (μ:ℂ)))).mul
      ((analyticAt_const (v := (1:ℂ))).sub
        ((analyticAt_const (v := (μ:ℂ))).mul analyticAt_id))
  have hr : AnalyticAt ℂ (rotated μ) z :=
    (analyticAt_const (v := -I)).mul (hn.div hd h.den)
  exact (analyticAt_const (v := (1/2:ℂ))).add
    (((analyticAt_const (v := I)).mul (hr.clog h.cut)).div
      (analyticAt_const (v := (Real.pi:ℂ))) (ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem potential_re (μ : ℝ) (z : ℂ) :
    (potential μ z).re = 1/2 - arg (rotated μ z) / Real.pi := by
  rw [potential,add_re,div_ofReal_re,I_mul_re,log_im,neg_div]
  norm_num [sub_eq_add_neg]

theorem Regular.bounds (h : Regular μ z) :
    (potential μ z).re ∈ Icc 0 1 := by
  rw [potential_re]
  obtain ⟨ha,hb⟩ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr h.right)
  have hu : arg (rotated μ z) / Real.pi ≤ 1/2 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hl : -(1/2) ≤ arg (rotated μ z) / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  constructor <;> linarith

theorem potential_outer (hp : 0 < μ) (hm : μ < 1) (hz : z.im = 0)
    (hb : |z.re| ≤ 1) (hout : μ < |z.re|) : (potential μ z).re = 1 := by
  have h := regular_real hp hm hz hb hout.ne'
  have he : arg (rotated μ z) = -(Real.pi/2) := by
    rw [arg_eq_neg_pi_div_two_iff]
    refine ⟨by simp [rotated_re,hz],?_⟩
    rw [rotated_real_im μ hz,neg_lt_zero]
    have hs : 0 < z.re^2 - μ^2 := by nlinarith [sq_abs z.re]
    exact div_pos (mul_pos hs (one_sub_pos hp hm hb)) (normSq_pos.mpr h.den)
  rw [potential_re,he]
  have := Real.pi_pos
  field_simp
  ring

theorem Regular.real_arc (h : Regular μ z) (hz : ‖z‖ = 1) :
    (potential μ z).im = 0 := by
  have he : normSq (N μ z) - normSq (D μ z) =
      4*μ*(1-μ^2)*z.re*(normSq z-1) := by
    simp only [N,D,normSq_apply,mul_re,mul_im,sub_re,sub_im,add_re,add_im,one_re,
      one_im,ofReal_re,ofReal_im]
    ring
  rw [normSq_eq_norm_sq z,hz,one_pow,sub_self,mul_zero] at he
  have hn : ‖N μ z‖ = ‖D μ z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [← normSq_eq_norm_sq] using sub_eq_zero.mp he)
  have hu : ‖rotated μ z‖ = 1 := by
    rw [rotated,norm_mul,norm_neg,norm_I,one_mul,norm_div,hn,div_self
      (norm_ne_zero_iff.mpr h.den)]
  rw [potential,add_im,div_ofReal_im,I_mul_im,log_re,hu,Real.log_one]
  norm_num
end Goldberg.Barrier
