import Goldberg.Covering.BoundedDirichlet

noncomputable section
namespace Goldberg.Direct
open Barrier DefinitionReview

/-- The Dirichlet problem has a solution and every solution gives A₂. -/
theorem harmonic_formula :
    (∃ U, PaperDirichlet U) ∧
    ∀ U, PaperDirichlet U → A₂ = Real.tan (Real.pi / 4 * (1 - U (Real.sqrt 2))) := by
  obtain ⟨g, hg⟩ := exists_normalized_lens
  obtain ⟨μ, hp, hm, chart⟩ := hg.right
  obtain ⟨h, hc⟩ := chart.canonical hp hm
  have hv := (chart.h.dirichlet hp hm).toPaper
  refine ⟨⟨_, hv⟩, ?_⟩
  intro U hu
  change A₂ = Real.tan (Real.pi / 4 * (1 - U rootTwo))
  rw [hu.unique_on_Q hv rootTwo_mem, harmonicValue_fold,
    foldUpper_pos (show 0 ≤ rootTwo.im by simp [rootTwo]), chart.h.center,
    center_angle hp hm, Real.tan_arctan, value, hc.intrinsic]

/-- The three parts of Theorem 1.1, with no analytic input hypotheses. -/
theorem main :
    A₂ = μ₂ ∧ IsLeast paperRadii μ₂ ∧
    (∃ U, PaperDirichlet U) ∧
    (∀ U, PaperDirichlet U → A₂ = Real.tan (Real.pi / 4 * (1 - U (Real.sqrt 2)))) ∧
    ∃ h, Canonical μ₂ h ∧ ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔ ExtremalForm f h :=
  ⟨value, minimum_and_extremals.1, harmonic_formula.1, harmonic_formula.2,
    minimum_and_extremals.2⟩

end Goldberg.Direct

namespace Goldberg
open Barrier DefinitionReview

/-- Theorem 1.1. The minimum, harmonic formula and classification of all extremals. -/
theorem main_theorem :
    A₂ = μ₂ ∧ IsLeast paperRadii μ₂ ∧
    (∃ U, PaperDirichlet U) ∧
    (∀ U, PaperDirichlet U → A₂ = Real.tan (Real.pi / 4 * (1 - U (Real.sqrt 2)))) ∧
    ∃ h, Canonical μ₂ h ∧ ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔ ExtremalForm f h := Direct.main

end Goldberg
