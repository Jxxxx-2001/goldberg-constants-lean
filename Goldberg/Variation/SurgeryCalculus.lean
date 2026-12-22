import Goldberg.Variation.SurgeryMultipliers
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic.Linarith

/-! Holomorphic substitution in a complex Banach algebra. One lifted
series works simultaneously at every contractive scalar character. -/
noncomputable section
namespace Goldberg.Surgery
open FormalMultilinearSeries Metric Filter
open scoped Topology NNReal

section
variable {E : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℂ E] [CompleteSpace E]
variable {c : ℂ} {R : ℝ} {g : ℂ → ℂ}

omit [CompleteSpace E] in
theorem radius_transfer (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p.radius ≤ (ofScalars E p.coeff).radius := by
  apply radius_le_of_le
  intro n
  rw [ofScalars_norm]
  have h := (p n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at h
  exact h

variable [NormedAlgebra ℝ E] [IsScalarTower ℝ ℂ E] {ρ r : ℝ}

end

-- Keep the existing instance arguments and their order at the theorem boundary.

end Goldberg.Surgery
