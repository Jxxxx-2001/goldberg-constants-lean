import Goldberg.CandidateFillExtension

/-! A holomorphic quotient coordinate for the specified subgroup already
determines the complete candidate. The orientation of the two punctures is
chosen within the proof. -/
noncomputable section
open Set Topology UpperHalfPlane Filter
open scoped Manifold
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg
namespace CandidateFill

variable {μ : ℝ} {q : ℍ → punctures μ} {h u v : ℂ → ℂ}

theorem neg_mem {z : ℂ} (hz : z ∈ punctures μ) : -z ∈ punctures μ := by
  refine ⟨mem_disk.mpr (by simpa using mem_disk.mp hz.1),?_⟩
  intro he
  apply hz.2
  rcases mem_insert_iff.mp he with h|h
  · exact Or.inr (neg_injective h)
  · exact Or.inl (neg_eq_iff_eq_neg.mp h)

def reflect (μ : ℝ) : punctures μ ≃ₜ punctures μ where
  toFun w := ⟨-w.val,neg_mem w.property⟩
  invFun w := ⟨-w.val,neg_mem w.property⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

theorem Charts.reflect (hc : Charts μ h u v) :
    Charts μ (fun z => h (-z)) (-u) (-v) := by
  refine ⟨hc.au.neg,hc.av.neg,?_,?_,?_,?_⟩
  · simpa using hc.iu
  · simpa using hc.iv
  · intro w hw hn
    obtain ⟨hp,he,hs⟩ := hc.left w hw hn
    exact ⟨neg_mem hp,by simpa using he,fun e => hs (neg_injective e)⟩
  · intro w hw hn
    obtain ⟨hp,he⟩ := hc.right w hw hn
    exact ⟨neg_mem hp,by simpa using he⟩

theorem oriented (hμ : 0 < μ) (h1 : μ < 1)
    (hq : IsQuotientCoveringMap q H₂) (hd : MDiff (coord q))
    (he : ∀ τ, h (coord q τ) = lambdaRatio τ) (hc : Charts μ h u v)
    (eu : u 0 = -(μ : ℂ)) (ev : v 0 = (μ : ℂ)) :
    ∃ H, Canonical μ H := by
  obtain ⟨H,hH,hHh⟩ := hc.fill (descent_analytic hq hd he) (descent_omits hq he) eu ev
  exact ⟨H,hμ,h1,hH,q,hq,fun τ => (hHh (q τ).property).trans (he τ)⟩

end CandidateFill

open CandidateFill

/-- Fill the two cusps of the subgroup quotient. No local expansion of the
quotient map or assignment of the punctures to the cusps is assumed. -/
theorem canonical_of_quotient {μ : ℝ} {q : ℍ → punctures μ} (hμ : 0 < μ) (h1 : μ < 1)
    (hq : IsQuotientCoveringMap q H₂) (hd : MDiff (fun τ : ℍ => (q τ : ℂ))) :
    ∃ h, Canonical μ h := by
  obtain ⟨h,he⟩ := descends hq
  obtain ⟨u,v,hc⟩ := charts hq hd he
  obtain ⟨eu,ev,hne⟩ := hc.endpoints (descent_analytic hq hd he) (descent_omits hq he)
  simp only [mem_insert_iff,mem_singleton_iff] at eu ev
  rcases eu with eu|eu
  · exact oriented hμ h1 hq hd he hc eu (ev.resolve_left fun e => hne (eu.trans e.symm))
  · have ev' := ev.resolve_right fun e => hne (eu.trans e.symm)
    have he' (τ : ℍ) :
        h (-coord (reflect μ ∘ q) τ) = lambdaRatio τ := by
      change h (- -coord q τ) = _
      rw [neg_neg,he]
    exact oriented hμ h1 (hq.homeomorph_comp (reflect μ)) hd.neg
      he' hc.reflect (congrArg Neg.neg eu) (by simp [ev'])

/-- An equivalent form accepting a coordinate on the actual orbit space. -/
theorem canonical_of_surface {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1)
    (φ : Surface H₂ ≃ₜ punctures μ)
    (hd : MDiff (fun τ : ℍ => (φ (quotientChart H₂ τ) : ℂ))) :
    ∃ h, Canonical μ h :=
  canonical_of_quotient hμ h1 ((chartCover H₂).homeomorph_comp φ) hd

end Goldberg
