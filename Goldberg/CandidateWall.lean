import Goldberg.CandidateMirror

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

theorem wall_frequent (b : Bool) (z : ℍ) :
    ∃ᶠ x in 𝓝[≠] (z:ℂ), axis b (ofComplex x) = axis b z := by
  let c : ℝ → ℂ := fun t => (cross b z : ℂ) + t * Complex.I
  let p : ℝ → ℍ := fun t => cross b (ofComplex (c t))
  have ht : Tendsto c (𝓝[>] 0) (𝓝 (cross b z : ℂ)) := by
    have hc : Continuous c := by unfold c; fun_prop
    simpa [c] using hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  have hp : Tendsto p (𝓝[>] 0) (𝓝 z) := by
    have ht' := (tendsto_ofComplex _).comp ht
    simpa only [cross_cross,Function.comp_def] using
      ((continuous_cross b).tendsto (cross b z)).comp ht'
  have hval (t : ℝ) (ht : 0 < t) : (cross b (p t) : ℂ) = c t := by
    have hc : 0 < (c t).im := by simpa [c] using add_pos (cross b z).im_pos ht
    unfold p
    rw [cross_cross,ofComplex_apply_of_im_pos hc,coe_mk]
  have hp' : Tendsto (fun t => (p t:ℂ)) (𝓝[>] 0) (𝓝[≠] (z:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_coe.tendsto _).comp hp,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    intro he
    have eq := hval t ht
    rw [UpperHalfPlane.ext he] at eq
    have eq' := congrArg Complex.im eq
    simp [c] at eq'
    linarith
  intro hn
  obtain ⟨t,he,ht'⟩ := ((hp'.eventually hn).and self_mem_nhdsWithin).exists
  apply he
  rw [ofComplex_apply,← cross_re,← cross_re,← coe_re,hval t ht']
  simp [c]

end Goldberg.Candidate
