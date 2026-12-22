import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.LinearCombination

/-! Morera gluing across a vertical segment. A rectangle that straddles
the segment is divided into two rectangles sharing a vertical edge. -/
noncomputable section
open Set Complex Metric MeasureTheory
open scoped Topology Interval
namespace Goldberg.CandidateFill

private theorem split_horizontal {f : ℂ → ℂ} {z w : ℂ} {x y : ℝ}
    (hc : ContinuousOn f (Rectangle z w)) (hx : x ∈ [[z.re,w.re]]) (hy : y ∈ [[z.im,w.im]]) :
    (∫ t : ℝ in z.re..x, f (t + y * I)) +
    (∫ t : ℝ in x..w.re, f (t + y * I)) =
    (∫ t : ℝ in z.re..w.re, f (t + y * I)) := by
  have hh : ContinuousOn (fun t : ℝ => f (t + y * I)) [[z.re,w.re]] := by
    refine hc.comp (show ContinuousOn (fun t : ℝ => (t:ℂ) + y * I) _ by fun_prop) ?_
    intro t ht
    simp [Rectangle,mem_reProdIm,ht,hy]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hh.mono (uIcc_subset_uIcc_left hx)).intervalIntegrable)
    ((hh.mono (uIcc_subset_uIcc_right hx)).intervalIntegrable)

theorem conservative_of_half {f : ℂ → ℂ} {U : Set ℂ} {x : ℝ}
    (hc : ContinuousOn f U) (hd : ∀ w ∈ U, w.re ≠ x → AnalyticAt ℂ f w) :
    IsConservativeOn f U := by
  have hpiece (z w : ℂ) (h : Rectangle z w ⊆ U)
      (hx : x ∉ Ioo (min z.re w.re) (max z.re w.re)) :
      wedgeIntegral z w f + wedgeIntegral w z f = 0 := by
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f z w (hc.mono h) ?_
    intro a ha
    have ha' : a ∈ Rectangle z w :=
      ⟨⟨ha.1.1.le,ha.1.2.le⟩,⟨ha.2.1.le,ha.2.2.le⟩⟩
    exact (hd a (h ha') (fun e => hx (e ▸ ha.1))).differentiableAt.differentiableWithinAt
  intro z w h
  rw [← add_eq_zero_iff_eq_neg]
  by_cases hx : x ∈ Ioo (min z.re w.re) (max z.re w.re)
  · have hm : x ∈ [[z.re,w.re]] := ⟨hx.1.le,hx.2.le⟩
    have hl : Rectangle z ⟨x,w.im⟩ ⊆ U :=
      fun a ha => h ⟨uIcc_subset_uIcc_left hm ha.1,ha.2⟩
    have hr : Rectangle ⟨x,z.im⟩ w ⊆ U :=
      fun a ha => h ⟨uIcc_subset_uIcc_right hm ha.1,ha.2⟩
    have h₁ := hpiece _ _ hl (by simp [mem_Ioo]; grind)
    have h₂ := hpiece _ _ hr (by simp [mem_Ioo]; grind)
    simp only [wedgeIntegral_add_wedgeIntegral_eq] at h₁ h₂ ⊢
    rw [← split_horizontal (hc.mono h) hm left_mem_uIcc,
        ← split_horizontal (hc.mono h) hm right_mem_uIcc]
    linear_combination h₁ + h₂
  · exact hpiece z w h hx

theorem analyticAt_of_continuousOn_half (f : ℂ → ℂ) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (ball z r))
    (hd : ∀ w ∈ ball z r, w.re ≠ z.re → AnalyticAt ℂ f w) :
    AnalyticAt ℂ f z :=
  ((isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
    ⟨conservative_of_half hc hd,hc⟩).analyticAt (ball_mem_nhds _ hr)

end Goldberg.CandidateFill
