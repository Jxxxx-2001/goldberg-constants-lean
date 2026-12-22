import Goldberg.Monodromy.TraceNumeric
import Goldberg.DerivativeBounds.AnnularCircle
import Goldberg.Definitions.Profile
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Goldberg
open Real Set Words

def AnnulusLift (K : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → DifferentiableAt ℂ L z) ∧
    ∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo (innerRadius K) 1

end Goldberg
