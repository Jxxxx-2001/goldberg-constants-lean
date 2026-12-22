import Goldberg.Covering.CandidateMirror

/-! Vertical displacements in the appropriate coordinate accumulate on
every point of a wall. Deck transformations act analytically. -/
noncomputable section
open Set UpperHalfPlane ModularGroup Filter Topology
open scoped MatrixGroups
namespace Goldberg.Candidate

theorem deck_analytic (g : Deck) (z : ℍ) :
    AnalyticAt ℂ (fun w : ℂ => ((g • ofComplex w : ℍ) : ℂ)) z := by
  obtain ⟨G,_,he⟩ := g.property
  simp only [Subgroup.smul_def, ← he,sl2zToPSL2R_smul]
  exact UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) G))
    (lt_of_lt_of_eq zero_lt_one (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) G).det_coe.symm) z

theorem analyticAt_deck_comp (P : ℍ → ℂ) (g : Deck) (z : ℍ)
    (h : AnalyticAt ℂ (P ∘ ofComplex) ((g • z : ℍ):ℂ)) :
    AnalyticAt ℂ (fun w : ℂ => P (g • ofComplex w)) z := by
  have ha : AnalyticAt ℂ (P ∘ ofComplex)
      ((g • ofComplex (z:ℂ) : ℍ):ℂ) := by rwa [ofComplex_apply]
  simpa only [Function.comp_def,ofComplex_apply] using ha.comp (f := fun w : ℂ => ((g • ofComplex w : ℍ) : ℂ)) (deck_analytic g z)

theorem continuous_cross (b : Bool) : Continuous (cross b) := by
  cases b
  · exact continuous_const_smul
      (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) S))
  · exact continuous_id

theorem continuous_axis (b : Bool) : Continuous (axis b) := by
  simpa only [Function.comp_def,cross_re] using continuous_re.comp (continuous_cross b)

theorem tendsto_ofComplex (z : ℍ) :
    Tendsto ofComplex (𝓝 (z:ℂ)) (𝓝 z) := by
  simpa only [ofComplex_apply] using
    (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt.tendsto

end Goldberg.Candidate
