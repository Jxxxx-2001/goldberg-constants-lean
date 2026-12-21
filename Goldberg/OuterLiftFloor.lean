import Goldberg.OuterLiftWindow
import Mathlib.Analysis.Complex.AbsMax

/-! Interpolate the positive margin on the intermediate circle to a linear
lower bound for the harmonic height on a closed annulus. -/
noncomputable section
namespace Goldberg.Outer
open Annular Set Real Metric
set_option maxHeartbeats 800000

def baseR : ℝ := 0.02551

theorem baseR_pos : 0 < baseR := by norm_num [baseR]

theorem baseR_slack : log baseR - log (innerRadius 7) < 0.0846 := by
  have hj : 0 < innerRadius 7 := exp_pos _
  have h := log_slack
  have h' := log_le_sub_one_of_pos (show 0 < baseR / 0.0255 by norm_num [baseR])
  rw [log_div (by norm_num) hj.ne'] at h
  rw [log_div baseR_pos.ne' (by norm_num)] at h'
  unfold baseR at *
  linarith

theorem baseR_span : 2 < log 0.2 - log baseR := by
  rw [← log_div (by norm_num) baseR_pos.ne', lt_log_iff_exp_lt (by unfold baseR; positivity),
    show (2:ℝ) = 1 + 1 by norm_num, exp_add]
  have h₁ : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
  exact (mul_le_mul h₁ h₁ (exp_pos _).le (by norm_num)).trans_lt (by norm_num [baseR])

def height (L : ℂ → ℂ) (z : ℂ) := log ‖z‖ - log (innerRadius 7) + (L z).re

variable {L : ℂ → ℂ}

theorem TraceLift.height_pos (h : TraceLift L) {z : ℂ} (hz : z ∈ ann) :
    0 < height L z := by
  have he := log_lt_log (show 0 < innerRadius 7 from exp_pos _) (h.maps z hz).1
  rw [norm_mul,Complex.norm_exp,log_mul (norm_ne_zero_iff.mpr (ann_ne hz))
    (exp_pos _).ne',log_exp] at he
  unfold height
  linarith

theorem TraceLift.floor (h : TraceLift L) {z : ℂ} (hz : ‖z‖ ∈ Icc baseR 0.2) :
    0.96 * (log ‖z‖ - log baseR) ≤ height L z := by
  let U : Set ℂ := {w | ‖w‖ ∈ Icc baseR 0.2}
  have hc : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hb : Bornology.IsBounded U := isBounded_closedBall.subset
    (show U ⊆ closedBall 0 0.2 from fun w hw => mem_closedBall_zero_iff.mpr hw.2)
  have hs : U ⊆ ann := fun w hw => ⟨lt_of_lt_of_le (by norm_num [baseR]) hw.1,
    hw.2.trans_lt (by norm_num)⟩
  let F : ℂ → ℂ := fun w => Complex.exp ((-25:ℂ) * L w) / w
  let M := exp (25 * (0.96 * log baseR - log (innerRadius 7)))
  have hF : DifferentiableOn ℂ F (closure U) := by
    rw [hc.closure_eq]
    exact fun w hw => ((((h.holo w (hs hw)).const_mul (-25)).cexp).div
      (differentiableAt_id (𝕜:=ℂ) (x:=w)) (ann_ne (hs hw))).differentiableWithinAt
  have iffF (w : ℂ) (hw : w ∈ U) :
      ‖F w‖ ≤ M ↔ 0.96 * (log ‖w‖ - log baseR) ≤ height L w := by
    have hp := norm_pos_iff.mpr (ann_ne (hs hw))
    unfold F M height
    rw [norm_div,Complex.norm_exp, div_le_iff₀ hp,
      show exp (25 * (0.96 * log baseR - log (innerRadius 7))) * ‖w‖ =
        exp (25 * (0.96 * log baseR - log (innerRadius 7)) + log ‖w‖) by
          rw [exp_add,exp_log hp],exp_le_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,Complex.re_ofNat,
      Complex.im_ofNat,neg_zero,zero_mul,sub_zero]
    constructor <;> intro he <;> linarith
  apply (iffF z hz).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb hF.diffContOnCl _ (subset_closure hz)
  intro w hw
  have hm : w ∈ U := hc.frontier_subset hw
  apply (iffF w hm).mpr
  by_cases hi : ‖w‖ = baseR
  · rw [hi,sub_self,mul_zero]
    exact (h.height_pos (hs hm)).le
  have ho : ‖w‖ = 0.2 := by
    by_contra hn
    have hm' : w ∈ (fun z : ℂ => ‖z‖) ⁻¹' Ioo baseR 0.2 :=
      ⟨hm.1.lt_of_ne (Ne.symm hi),hm.2.lt_of_ne hn⟩
    exact hw.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_norm).mem_nhds hm')
        (fun _ hx => ⟨hx.1.le,hx.2.le⟩)))
  have he := h.window ho
  rw [log_div (by norm_num) (show 0 < innerRadius 7 from exp_pos _).ne'] at he
  have hlog := log_le_log (by norm_num : (0:ℝ) < 0.0255) (by norm_num [baseR] : 0.0255 ≤ baseR)
  unfold height
  rw [ho]
  linarith [baseR_span]

end Goldberg.Outer
