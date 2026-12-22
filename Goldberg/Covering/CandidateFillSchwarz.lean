import Goldberg.Covering.CandidateFillMorera
import Goldberg.Covering.CandidateMirror

/-! Removing a vertical cut in the upper half-plane and its image
by modular inversion. -/
noncomputable section
open Set Metric UpperHalfPlane
open scoped Topology Manifold
namespace Goldberg.CandidateFill
open Goldberg.Candidate

private theorem vertical (f : ℍ → ℂ) {z : ℍ} {U : Set ℍ}
    (hu : U ∈ 𝓝 z) (hc : ContinuousOn f U)
    (hd : ∀ w ∈ U, w.re ≠ z.re → AnalyticAt ℂ (f ∘ ofComplex) (w:ℂ)) :
    AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (isOpenEmbedding_coe.image_mem_nhds.mpr hu)
  refine analyticAt_of_continuousOn_half (f ∘ ofComplex) hr ?_ ?_
  · refine hc.comp ?_ ?_
    · intro w hw
      obtain ⟨τ,_,rfl⟩ := hs hw
      exact (mdifferentiableAt_ofComplex τ.im_pos).continuousAt.continuousWithinAt
    · intro w hw
      obtain ⟨τ,hτ,rfl⟩ := hs hw
      rwa [ofComplex_apply]
  · intro w hw hn
    obtain ⟨τ,hτ,rfl⟩ := hs hw
    exact hd τ hτ hn

private theorem cross_md (b : Bool) : MDiff (cross b) := by
  cases b
  · exact UpperHalfPlane.mdifferentiable_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
      (by rw [Matrix.SpecialLinearGroup.det_mapGL]; exact zero_lt_one)
  · exact mdifferentiable_id

private theorem cross_pull (b : Bool) (f : ℍ → ℂ) (z : ℍ)
    (ha : AnalyticAt ℂ (f ∘ ofComplex) (cross b z : ℂ)) :
    AnalyticAt ℂ (f ∘ cross b ∘ ofComplex) (z:ℂ) := by
  let g : ℍ → ℂ := fun w => cross b w
  have hg : MDiff g := mdifferentiable_coe.comp (cross_md b)
  have hg' : AnalyticAt ℂ (g ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet _ z.im_pos
  have ha' : AnalyticAt ℂ (f ∘ ofComplex) ((g ∘ ofComplex) (z:ℂ)) := by
    rw [Function.comp_apply, ofComplex_apply]
    exact ha
  refine (ha'.comp hg').congr ?_
  exact Filter.Eventually.of_forall fun w => by simp [g]

theorem analyticAt_of_continuousOn_half_axis (b : Bool) (f : ℍ → ℂ) {z : ℍ} {U : Set ℍ}
    (hu : U ∈ 𝓝 z) (hc : ContinuousOn f U)
    (hd : ∀ w ∈ U, axis b w ≠ axis b z → AnalyticAt ℂ (f ∘ ofComplex) (w:ℂ)) :
    AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) := by
  have hx := (cross_md b).continuous
  have hv : cross b ⁻¹' U ∈ 𝓝 (cross b z) :=
    hx.continuousAt.preimage_mem_nhds (by rwa [cross_cross])
  have hv' : ContinuousOn (f ∘ cross b) (cross b ⁻¹' U) :=
    hc.comp hx.continuousOn fun _ h => h
  have hd' (w : ℍ) (hw : w ∈ cross b ⁻¹' U) (hne : w.re ≠ (cross b z).re) :
      AnalyticAt ℂ ((f ∘ cross b) ∘ ofComplex) (w:ℂ) := by
    apply cross_pull b f w
    apply hd _ hw
    rwa [← cross_re,← cross_re,cross_cross]
  have h := cross_pull b (f ∘ cross b) z (vertical _ hv hv' hd')
  simpa only [Function.comp_def,cross_cross] using h

end Goldberg.CandidateFill
