import Goldberg.OuterLiftFloor
import Goldberg.NodeDerivative

/-! The zero Fourier mode measures the actual angular mean on the comparison circle. -/
noncomputable section
namespace Goldberg.Outer
open AddCircle Annular Metric Set Real
set_option maxHeartbeats 800000
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def circum (L : ℂ → ℂ) (t : ℝ) := height L (circleMap 0 baseR t)

theorem circle_norm (t : ℝ) : ‖circleMap 0 baseR t‖ = baseR :=
  mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 baseR_pos.le t)

theorem circle_ann (t : ℝ) : circleMap 0 baseR t ∈ ann := by
  change ‖circleMap 0 baseR t‖ ∈ Ioo 0.0255 1
  rw [circle_norm]
  constructor <;> norm_num [baseR]

variable {L : ℂ → ℂ}

theorem TraceLift.circle_cont (h : TraceLift L) :
    Continuous (fun y => L (circleMap 0 baseR y)) :=
  continuous_iff_continuousAt.mpr fun y =>
    (h.holo _ (circle_ann y)).continuousAt.comp (continuous_circleMap _ _).continuousAt

theorem TraceLift.circum_cont (h : TraceLift L) : Continuous (circum L) := by
  unfold circum height
  simp only [circle_norm]
  exact continuous_const.add (Complex.continuous_re.comp h.circle_cont)

theorem TraceLift.circum_pos (h : TraceLift L) (y : ℝ) : 0 ≤ circum L y :=
  (h.height_pos (circle_ann y)).le

theorem TraceLift.mean (h : TraceLift L) (a : ℝ) :
    (∫ y in a..a + 2*π, circum L y) < 2 * π * 0.0846 := by
  have h₀ := (circularLiftBoundaryBounds (show 0 < (0.0255:ℝ) by norm_num)
    (by norm_num) (show baseR ∈ Ioo 0.0255 1 by constructor <;> norm_num [baseR])
    (show 0 < innerRadius 7 from exp_pos _) h.holo h.maps (Nat.succ_pos 0)).1
  rw [circularLaurentCoeff,neg_zero,zpow_zero,one_mul,
    fourierCoeff_eq_intervalIntegral _ _ a] at h₀
  simp only [neg_zero,fourier_zero,one_mul,Node.trace_coe,Complex.smul_re,smul_eq_mul,
    neg_nonneg] at h₀
  have h₁ : (∫ y in a..a+2*π, (L (circleMap 0 baseR y)).re) ≤ 0 := by
    change (∫ y in a..a+2*π, Complex.reCLM (L (circleMap 0 baseR y))) ≤ 0
    rw [Complex.reCLM.intervalIntegral_comp_comm (h.circle_cont.intervalIntegrable _ _)]
    exact nonpos_of_mul_nonpos_right h₀ (by positivity : 0 < 1 / (2*π))
  simp only [circum,height,circle_norm]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun y => (L (circleMap 0 baseR y)).re) from
      Complex.continuous_re.comp h.circle_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]
  exact (add_le_of_nonpos_right h₁).trans_lt (mul_lt_mul_of_pos_left baseR_slack (by positivity))

end Goldberg.Outer
