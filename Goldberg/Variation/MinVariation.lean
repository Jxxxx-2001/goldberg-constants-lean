import Goldberg.Definitions.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Goldberg.Variation.Separation
import Goldberg.Variation.GeometryDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Goldberg
open Set Filter Geometry
open scoped Topology ComplexConjugate

/-- The precise two-sided motion needed from local surgery. -/
def Motions (a b s c : ℂ) : Prop :=
  ∀ d : ℂ × ℂ, ∃ A B S : ℝ → ℂ, A 0 = a ∧ B 0 = b ∧ S 0 = s ∧
    HasDerivAt A (-V a c d) 0 ∧ HasDerivAt B (-V b c d) 0 ∧
    HasDerivAt S (-V s c d) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ g : ℂ → ℂ, Triple g (A t) (B t) (S t)

theorem right_decrease {F : ℝ → ℝ} {q : ℝ} (hd : HasDerivAt F q 0) (hq : q < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F t < F 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hq),
    self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  simp only [zero_add,smul_eq_mul] at ht
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr h))) ht

end Goldberg
