import Goldberg.StarEnergy.StarEnergy
import Goldberg.Minimization.DirectVariation
import Goldberg.Minimization.DirectGeometry
import Goldberg.Minimization.RoundTwo
import Goldberg.Monodromy.ChordGeometry
import Goldberg.Variation.SurgeryRealization
import Goldberg.Minimization.ExtremalOrbit
import Goldberg.Definitions.OriginalDefinition

noncomputable section
namespace Goldberg.Direct

variable {a b s : ℂ} {f h : ℂ → ℂ}

/-- Section 4.3 now supplies the trace input for both uses of the profile. -/
theorem small_profile_of_energy {g : ℂ → ℂ}
    (hf : Admissible g) (hr : radius g ≤ 0.0255) :
    (∃ a b s, Triple g a b s) ∨ (∃ a b s, Triple (swap g) a b s) := by
  obtain ⟨A,B,h,ha,hb,hn⟩ := hf
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact Or.inr (small_triple Star.outer_trace derivative_bounds.2 h.reverse ha hl (by rwa [radius_swap]))
  · exact Or.inl (small_triple Star.outer_trace derivative_bounds.2 h hb hl hr)

theorem attained :
    ∃ f a b s, Triple f a b s ∧ radius f = A₂ := by
  obtain ⟨f,a,b,s,hf,hu,hm⟩ := radius_minimum_triple
  have hmem : radius f ∈ radii := ⟨f,hf.admissible,rfl⟩
  have hb : BddBelow radii := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact radius_nonneg _
  refine ⟨f,a,b,s,hf,le_antisymm (le_csInf ⟨_,hmem⟩ ?_) (csInf_le hb hmem)⟩
  rintro _ ⟨g,hg,rfl⟩
  by_cases hr : radius g ≤ 0.0255
  · rcases small_profile_of_energy hg hr with ⟨x,y,z,h⟩ | ⟨x,y,z,h⟩
    · exact hm g x y z h
    · simpa only [radius_swap] using hm _ x y z h
  · linarith [μ₂_lt_cutoff]

/-- A minimizer of the original radius cannot have two distinct zeros. -/
theorem coalescence (ht : Triple f a b s) (hm : radius f = A₂) : a = b := by
  by_contra hab
  have hr : radius f ≤ 0.0255 := by linarith [A₂_lt_cutoff]
  obtain ⟨c,hc,hf,ha,hb,hs,hcrit⟩ := critical_point ht hab hr
  have motion : Motions a b s c := by
    intro d
    obtain ⟨D,φ,hφ⟩ := Surgery.localSurgery ht hab hr hc hf ha hb hs d
    exact hφ.triple ht
  obtain ⟨u,v,w,hu,hv,hw,hsum,ha',hb',hs',hvel⟩ :=
    weights_three _ _ _ _ _ _ (no_descent ht hm motion)
  obtain ⟨hbal,hQ⟩ := balance hr hc hu hv hw ha' hb' hs' hvel
  exact impossible hr hc hu hv hw hsum hbal ha' hb' hs' hcrit hQ

private theorem rigidity (hh : Canonical μ₂ h) (ht : Triple f a b s) (hm : radius f = A₂) :
    μ₂ ≤ radius f ∧ (radius f = μ₂ → Rotated f h) := by
  have he := coalescence ht hm
  subst b
  exact double_rigidity hh (inclusion_of_peripheralTrace hh Outer.peripheral) ht
    (by linarith [A₂_lt_cutoff])

/-- The attaining triple is obtained before identifying the infimum with μ₂. -/
theorem value : A₂ = μ₂ := by
  obtain ⟨f,a,b,s,ht,hm⟩ := attained
  obtain ⟨h,hh⟩ := canonical_μ₂
  exact le_antisymm candidate_upper ((rigidity hh ht hm).1.trans_eq hm)

theorem orbit (hh : Canonical μ₂ h) (g : ℂ → ℂ) :
    Admissible g ∧ radius g = A₂ ↔ ExtremalForm g h := by
  constructor
  · rintro ⟨hg,hm⟩
    rcases small_profile_of_energy hg (by linarith [A₂_lt_cutoff]) with ⟨x,y,z,ht⟩ | ⟨x,y,z,ht⟩
    · exact Or.inl ((rigidity hh ht hm).2 (hm.trans value))
    · have hm' := (radius_swap g).trans hm
      exact Or.inr ((rigidity hh ht hm').2 (hm'.trans value))
  · intro he
    exact ⟨he.admissible hh, he.radius.trans (hh.radius_eq.trans value.symm)⟩

open DefinitionReview

/-- The minimum and the full orbit with the paper's derivative multiplicities. -/
theorem minimum_and_extremals : IsLeast paperRadii μ₂ ∧
    ∃ h, Canonical μ₂ h ∧ ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔ ExtremalForm f h := by
  obtain ⟨h,hh⟩ := canonical_μ₂
  refine ⟨⟨⟨h,admissible_iff.mp hh.admissible,?_⟩,?_⟩,h,hh,fun f => ?_⟩
  · rw [← hh.radius_eq]
    exact max_radius hh.admissible
  · rintro r ⟨f,hf,hr⟩
    exact value.ge.trans ((lower (admissible_iff.mpr hf)).trans_eq hr.eq)
  · rw [← orbit hh f,value,← admissible_iff]
    constructor
    · exact fun ⟨hf,hr⟩ => ⟨hf,hr.eq⟩
    · rintro ⟨hf,hr⟩
      exact ⟨hf,hr ▸ max_radius hf⟩

end Goldberg.Direct
