import Goldberg.Covering.CandidateCell
import Goldberg.Covering.CandidateFill
import Mathlib.Analysis.Complex.OpenMapping

/-! A holomorphic extension with the prescribed cell data realizes the
actual H₂ quotient. Surjectivity and fiber equality suffice, since the
open mapping theorem supplies the required quotient topology. -/
noncomputable section
open Set UpperHalfPlane
open scoped Manifold
namespace Goldberg.Candidate.CellChart

variable {μ : ℝ} {P : ℍ → ℂ} (h : CellChart μ P)
include h

theorem extend_nonconstant : ∃ z w : ℍ, extend P z ≠ extend P w := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  let w : ℍ := ⟨2 * Complex.I,by norm_num⟩
  have hz : z ∈ inner := by
    rw [mem_inner,normSq_expansion]
    norm_num [z,UpperHalfPlane.re,UpperHalfPlane.im]
  have hw : w ∈ inner := by
    rw [mem_inner,normSq_expansion]
    norm_num [w,UpperHalfPlane.re,UpperHalfPlane.im]
  refine ⟨z,w,fun he => ?_⟩
  have he' := congrArg UpperHalfPlane.im
    (quotient_injective hz hw (h.extend_eq_iff.mp he))
  norm_num [z,w,UpperHalfPlane.im] at he'

theorem extend_open (hd : MDiff (extend P)) : IsOpenMap (extend P) := by
  let U : Set ℂ := {z | 0 < z.im}
  let f : ℂ → ℂ := extend P ∘ ofComplex
  have he (z : ℍ) : f (z:ℂ) = extend P z := by simp [f]
  have ha : AnalyticOnNhd ℂ f U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hd).analyticOnNhd isOpen_upperHalfPlaneSet
  have hc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  rcases ha.is_constant_or_isOpen hc with ⟨c,hconst⟩ | hopen
  · obtain ⟨z,w,hne⟩ := h.extend_nonconstant
    exact (hne ((he z).symm.trans ((hconst z z.im_pos).trans
      ((hconst w w.im_pos).symm.trans (he w))))).elim
  · intro V hV
    have hVU : ((↑) : ℍ → ℂ) '' V ⊆ U := by
      rintro _ ⟨z,_,rfl⟩
      exact z.im_pos
    rw [show extend P = f ∘ ((↑) : ℍ → ℂ) from funext fun z => (he z).symm]
    simpa only [Set.image_image,Function.comp_def] using
      hopen _ hVU (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV)

theorem quotient (hd : MDiff (extend P)) : IsQuotientCoveringMap h.q H₂ where
  toIsQuotientMap := ((h.extend_open hd).subtype_mk h.extend_mem).isQuotientMap
    (hd.continuous.subtype_mk _) h.q_surjective
  continuous_const_smul := (chartCover H₂).continuous_const_smul
  apply_eq_iff_mem_orbit := h.q_fiber
  disjoint := (chartCover H₂).disjoint

theorem canonical_of_md (hμ : 0 < μ) (h1 : μ < 1) (hd : MDiff (extend P)) :
    ∃ H, Canonical μ H := canonical_of_quotient hμ h1 (h.quotient hd) hd

end Goldberg.Candidate.CellChart
