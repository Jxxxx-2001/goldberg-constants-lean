import Goldberg.Monodromy.OuterLiftSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A rotating unit vector gives an oriented linear coordinate on the circle.
The midpoint of the two projected marks is the level of the cut. -/
noncomputable section
namespace Goldberg.Outer
open Real Set
open scoped unitInterval
set_option maxHeartbeats 700000

def axis (v : ℂ) : ℂ →L[ℝ] ℝ where
  toFun z := (z / v).re
  map_add' z w := by rw [add_div,Complex.add_re]
  map_smul' t z := by
    rw [smul_div_assoc,Complex.smul_re]
    rfl
  cont := by fun_prop

theorem axis_bound {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) : |axis v z| ≤ ‖z‖ := by
  exact (Complex.abs_re_le_norm (z/v)).trans (by rw [norm_div,hv,div_one])

theorem oriented_axis {a s : ℂ} (hne : a ≠ s) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ axis v s < axis v a := by
  have hn := sub_ne_zero.mpr hne
  have hp := norm_pos_iff.mpr hn
  let v := (a - s) / (‖a - s‖:ℂ)
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  · rw [← sub_pos,← map_sub]
    change 0 < ((a-s) / v).re
    rw [show (a-s)/v = (‖a-s‖:ℂ) by unfold v; rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hn],
      Complex.ofReal_re]
    exact hp

theorem circle_coordinate {a s : ℂ} (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255)
    {v : ℂ} (hv : ‖v‖ = 1) (θ : ℝ) :
    ∃ w : strip, ∀ t : I,
      axis v (outsideCircle ha hs w t) = (1/2:ℝ) * cos (2*π*t - θ) := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let w := Complex.log v + (log (1/2) : ℂ) - (θ:ℂ)*Complex.I
  have h (t : ℝ) : Complex.exp (w + t * period) =
      v * ((↑(1/2:ℝ):ℂ) * Complex.exp (↑(2*π*t - θ)*Complex.I)) := by
    have e : w + t * period = Complex.log v +
        ((log (1/2) : ℂ) + ↑(2*π*t - θ)*Complex.I) := by
      unfold w period
      push_cast
      ring
    rw [e,Complex.exp_add,Complex.exp_log hn,Complex.exp_add,
      ←Complex.ofReal_exp,exp_log (by norm_num)]
  have hw : w ∈ strip := by
    have h₀ := h 0
    rw [Complex.ofReal_zero,zero_mul,add_zero] at h₀
    change ‖Complex.exp w‖ ∈ Ioo 0.0255 1
    rw [h₀,norm_mul,hv,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num),
      Complex.norm_exp_ofReal_mul_I,mul_one]
    constructor <;> norm_num
  refine ⟨⟨w,hw⟩,fun t => ?_⟩
  change (Complex.exp (w + t.val * period)/v).re = _
  rw [h,mul_div_cancel_left₀ _ hn]
  simp [Complex.mul_re,Complex.exp_re,Complex.mul_im]

theorem cut_angles {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ∃ u : I, (∀ t : I, t ≤ u → cos θ ≤ cos (2*π*t - θ)) ∧
      (∀ t : I, u ≤ t → cos (2*π*t - θ) ≤ cos θ) := by
  let u : I := ⟨θ/π,div_nonneg hθ.1 pi_pos.le,(div_le_one pi_pos).mpr hθ.2⟩
  have hu : π*u = θ := mul_div_cancel₀ θ pi_pos.ne'
  refine ⟨u,?_,?_⟩
  · intro t ht
    have h' := mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ u from ht) pi_pos.le
    rw [←cos_abs (2*π*t - θ)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.2
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg pi_pos.le t.property.1]
  · intro t ht
    have h' := mul_le_mul_of_nonneg_left (show (u:ℝ) ≤ t from ht) pi_pos.le
    by_cases h : 2*π*t - θ ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi hθ.1 h (by linarith)
    rw [←cos_two_pi_sub (2*π*t - θ)]
    exact cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith)
      (by linarith [mul_le_mul_of_nonneg_left t.property.2 pi_pos.le])

end Goldberg.Outer
