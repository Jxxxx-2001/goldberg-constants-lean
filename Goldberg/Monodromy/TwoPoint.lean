import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Complex Set Metric

namespace Goldberg.TwoPoint

private theorem denominator_gap (b w : ℂ) :
    normSq (1 - star b * w) - normSq (w - b) =
      (1 - normSq b) * (1 - normSq w) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]
  ring

private theorem denom_larger {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ < 1) :
    ‖w - b‖ < ‖1 - star b * w‖ := by
  have h (v : ℂ) (hv : ‖v‖ < 1) : 0 < 1 - normSq v := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg v] : -(1:ℝ) < ‖v‖) hv]
  have hh := denominator_gap b w
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hh
  nlinarith [mul_pos (h b hb) (h w hw), norm_nonneg (w-b), norm_nonneg (1-star b*w)]

/-- Schwarz's lemma after sending the value at the origin to zero. -/
theorem centered_schwarz {ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖ψ z - ψ 0‖ ≤ ‖z‖ * ‖1 - star (ψ 0) * ψ z‖ := by
  let b := ψ 0
  let g := fun w => (ψ w - b) / (1 - star b * ψ w)
  have hb : ‖b‖ < 1 := mem_ball_zero_iff.mp (hm (mem_ball_self (by norm_num)))
  have hg {w : ℂ} (hw : w ∈ ball 0 1) := denom_larger hb (mem_ball_zero_iff.mp (hm hw))
  have hpos {w : ℂ} (hw : w ∈ ball 0 1) : 0 < ‖1 - star b * ψ w‖ :=
    (norm_nonneg _).trans_lt (hg hw)
  have hgdiff : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.sub (differentiableOn_const b)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const (star b)).mul hd))
      (fun w hw => norm_pos_iff.mp (hpos hw))
  have hgmap : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    change ‖(ψ w - b) / (1 - star b * ψ w)‖ ≤ 1
    rw [norm_div, div_le_iff₀ (hpos hw), one_mul]
    exact (hg hw).le
  have h := Complex.norm_le_norm_of_mapsTo_ball hgdiff hgmap (by simp [g,b])
    (mem_ball_zero_iff.mp hz)
  change ‖(ψ z - b) / (1 - star b * ψ z)‖ ≤ ‖z‖ at h
  rwa [norm_div, div_le_iff₀ (hpos hz)] at h

private theorem antipodes_sum (b : ℂ) (μ : ℝ) :
    normSq (-(μ:ℂ) - b) + normSq ((μ:ℂ) - b) -
      μ^2 * (normSq (1 - star b * -(μ:ℂ)) + normSq (1 - star b * (μ:ℂ))) =
      2 * (1 - μ^4) * normSq b := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]
  ring

/-- If both preimages lie in the closed disk of radius μ, the origin is fixed. -/
theorem fixes_zero_of_radius_le {ψ : ℂ → ℂ} {μ : ℝ} {a s : ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1))
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hpa : ψ a = -(μ:ℂ)) (hps : ψ s = (μ:ℂ)) (hr : max ‖a‖ ‖s‖ ≤ μ) : ψ 0 = 0 := by
  have h (z : ℂ) (hz : z ∈ ball 0 1) (hrz : ‖z‖ ≤ μ) :
      normSq (ψ z - ψ 0) ≤ μ^2 * normSq (1 - star (ψ 0) * ψ z) := by
    simp only [Complex.normSq_eq_norm_sq, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (centered_schwarz hd hm hz).trans (mul_le_mul_of_nonneg_right hrz (norm_nonneg _))
  have h₁ := h a ha ((le_max_left ..).trans hr)
  have h₂ := h s hs ((le_max_right ..).trans hr)
  rw [hpa] at h₁
  rw [hps] at h₂
  have hμ4 : μ^4 < 1 := pow_lt_one₀ hμ.le hμ1 (by decide)
  by_contra hn
  have hp := mul_pos (by linarith : 0 < 2*(1-μ^4)) (Complex.normSq_pos.mpr hn)
  linarith [antipodes_sum (ψ 0) μ]

/-- The larger preimage radius bounds the target radius. -/
theorem radius_le {ψ : ℂ → ℂ} {μ : ℝ} {a s : ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1))
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hpa : ψ a = -(μ:ℂ)) (hps : ψ s = (μ:ℂ)) : μ ≤ max ‖a‖ ‖s‖ := by
  by_contra! hr
  have h₀ := fixes_zero_of_radius_le hd hm ha hs hμ hμ1 hpa hps hr.le
  have h := Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h₀
    (mem_ball_zero_iff.mp hs)
  rw [hps, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at h
  exact (hr.not_ge (h.trans (le_max_right ..)))

/-- At the sharp radius the self-map is multiplication by a unit complex number. -/
theorem rotation_of_radius_eq {ψ : ℂ → ℂ} {μ : ℝ} {a s : ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1))
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hpa : ψ a = -(μ:ℂ)) (hps : ψ s = (μ:ℂ)) (hr : max ‖a‖ ‖s‖ = μ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn ψ (fun z => u * z) (ball 0 1) := by
  have h₀ := fixes_zero_of_radius_le hd hm ha hs hμ hμ1 hpa hps hr.le
  have hm' := hm.mono_right ball_subset_closedBall
  have h := Complex.norm_le_norm_of_mapsTo_ball hd hm' h₀ (mem_ball_zero_iff.mp hs)
  rw [hps, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at h
  have hn : ‖s‖ = μ := le_antisymm ((le_max_right ..).trans hr.le) h
  have hne : s ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hμ)
  have hds : ‖dslope ψ 0 s‖ = (1:ℝ) / 1 := by
    simp [dslope_of_ne _ hne, slope_def_module, h₀, hps, norm_inv, hn,
      abs_of_pos hμ, hμ.ne']
  obtain ⟨u, hu, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hd (by simpa [h₀] using hm') ⟨s, hs, hds⟩
  exact ⟨u, by simpa using hu, by simpa [h₀, smul_eq_mul, mul_comm] using he⟩

end Goldberg.TwoPoint
