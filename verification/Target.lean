import Goldberg

-- The constants below must inhabit the stated types without arguments.
example : Goldberg.GoldbergConjecture := Goldberg.goldberg_second_constant
example : Goldberg.A₂ = Goldberg.μ₂ := Goldberg.A₂_eq_μ₂

namespace Goldberg

example : (∃ U, Barrier.DirichletData U) ∧
    ∀ U, Barrier.DirichletData U →
      A₂ = Real.tan (Real.pi / 4 * (1 - U Barrier.rootTwo)) :=
  A₂_harmonic_formula

open DefinitionReview

example : IsLeast {r : ℝ | ∃ f, F₂ f ∧ MaxRadius f r} μ₂ :=
  geometric_minimum

example : ∃ h, Canonical μ₂ h ∧
    ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → f z = h (u*z)) ∨
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → 1 - f z = h (u*z)) := by
  simpa only [ExtremalForm,Rotated,Set.EqOn,mem_disk,swap] using original_extremals

example : ∀ (f : ℂ → ℂ) (a b s : ℂ), Data f {a,b} {s} →
    μ₂ + (1 / 25 : ℝ) * delta a b ^ 2 ≤ radius f ∧
      (a ≠ b → μ₂ + (1 / 25 : ℝ) * delta a b ^ 2 < radius f) :=
  fun _ _ _ _ h => split_separation h
end Goldberg
