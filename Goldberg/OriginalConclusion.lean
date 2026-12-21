import Goldberg.SecondConstant
import Goldberg.OriginalDefinition

/-! Statements with derivative multiplicities and an attained maximum.
The bound, comparison function and entire minimizing orbit refer to
the same geometric parameter. -/
noncomputable section
namespace Goldberg.DefinitionReview

theorem exact_infimum : sInf paperRadii = μ₂ := inf_eq.symm.trans A₂_eq_μ₂

theorem geometric_minimum : IsLeast paperRadii μ₂ := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  refine ⟨⟨h,admissible_iff.mp hc.admissible,?_⟩,?_⟩
  · rw [← hc.radius_eq]
    exact max_radius hc.admissible
  · rintro r ⟨f,hf,hr⟩
    exact (hc.conclusion.equality f (admissible_iff.mpr hf)).1.trans_eq hr.eq

theorem original_extremals : ∃ h, Canonical μ₂ h ∧
    ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔ ExtremalForm f h := by
  obtain ⟨h,hc,he⟩ := extremal_orbit
  refine ⟨h,hc,fun f => ?_⟩
  rw [← he f,A₂_eq_μ₂,← admissible_iff]
  constructor
  · exact fun ⟨hf,hr⟩ => ⟨hf,hr.eq⟩
  · rintro ⟨hf,hr⟩
    exact ⟨hf,hr ▸ max_radius hf⟩

end Goldberg.DefinitionReview
#print axioms Goldberg.DefinitionReview.exact_infimum
#print axioms Goldberg.DefinitionReview.geometric_minimum
#print axioms Goldberg.DefinitionReview.original_extremals
