import Goldberg.Covering.BarrierRealSymmetric
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-! Inverting extended disc charts, retaining the same inverse on the
closed domain and on its interior. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric Function TauCeti

variable {U W V : Set ℂ} {f : ℂ → ℂ}

theorem continuousOn_inverse (hc : IsCompact U) (hf : ContinuousOn f U) (hb : BijOn f U V) :
    ContinuousOn (invFunOn f U) V := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let e : U ≃ₜ V := Continuous.homeoOfEquivCompactToT2 (f := hb.equiv f)
    (hf.mapsToRestrict hb.mapsTo)
  have he (x : U) : (e x : ℂ) = f x := by
    simp only [e,← Homeomorph.coe_toEquiv,Continuous.toEquiv_homeoOfEquivCompactToT2,
      BijOn.equiv,Equiv.coe_ofBijective]
    rfl
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : V.domRestrict (invFunOn f U) = fun y => (e.symm y : ℂ) := by
    funext y
    apply hb.injOn (hb.surjOn.mapsTo_invFunOn y.2) (e.symm y).2
    rw [hb.invOn_invFunOn.2 y.2,← he,e.apply_symm_apply]
  rw [hn]
  exact continuous_subtype_val.comp e.symm.continuous

theorem bijOn_inverse (hs : U ⊆ W) (hi : InjOn f W) (hb : BijOn f U V) :
    BijOn (invFunOn f W) V U := by
  have hl := hi.leftInvOn_invFunOn
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    rwa [hl (hs hx)]
  constructor
  · intro y hy z hz he
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    obtain ⟨w,hw,rfl⟩ := hb.surjOn hz
    rw [hl (hs hx),hl (hs hw)] at he
    rw [he]
  intro x hx
  exact ⟨f x,hb.mapsTo hx,hl (hs hx)⟩

theorem holomorphic_inverse (hU : IsOpen U) (hs : U ⊆ W) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f W) (hb : BijOn f U V) : DifferentiableOn ℂ (invFunOn f W) V := by
  have hd := hf.invFunOn hU hb.injOn
  rw [hb.image_eq] at hd
  apply hd.congr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
  rw [hi.leftInvOn_invFunOn (hs hx),hb.injOn.leftInvOn_invFunOn hx]

theorem inverse_chart {p : ℂ} (hJ : IsJordanDomain U) (hp : p ∈ U) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closure U) ∧ DifferentiableOn ℂ f U ∧
      BijOn f U (ball 0 1) ∧ BijOn f (closure U) (closedBall 0 1) ∧
      BijOn f (frontier U) (sphere 0 1) ∧ f p = 0 := by
  obtain ⟨g,hc,hd,hb,hp',e,he⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hJ.isOpen hJ.isConnected hJ.isBounded hJ.isJordanCurve_frontier hp
  have hk : BijOn g (closedBall 0 1) (closure U) := by
    constructor
    · intro z hz
      rw [← he ⟨z,hz⟩]
      exact (e _).2
    constructor
    · intro z hz w hw heq
      exact congrArg Subtype.val (e.injective (show e ⟨z,hz⟩ = e ⟨w,hw⟩ from
        Subtype.ext (by rw [he,he]; exact heq)))
    intro z hz
    exact ⟨e.symm ⟨z,hz⟩,(e.symm ⟨z,hz⟩).2,by rw [← he,e.apply_symm_apply]⟩
  have hf : BijOn g (sphere 0 1) (frontier U) := by
    have hi := image_frontier_eq_frontier_image isOpen_ball
      (isBounded_ball (x := (0:ℂ)) (r := 1)) hd hb.injOn
      (by simpa only [closure_ball _ one_ne_zero] using hc) (fun _ _ => rfl)
    rw [frontier_ball _ one_ne_zero,hb.image_eq] at hi
    rw [← hi]
    exact (hk.injOn.mono sphere_subset_closedBall).bijOn_image
  refine ⟨_,continuousOn_inverse (isCompact_closedBall _ _) hc hk,
    holomorphic_inverse isOpen_ball ball_subset_closedBall hd hk.injOn hb,
    bijOn_inverse ball_subset_closedBall hk.injOn hb,
    bijOn_inverse (Subset.refl _) hk.injOn hk,
    bijOn_inverse sphere_subset_closedBall hk.injOn hf,?_⟩
  rw [← hp']
  exact hk.injOn.leftInvOn_invFunOn (mem_closedBall_self zero_le_one)

end Goldberg.Barrier
