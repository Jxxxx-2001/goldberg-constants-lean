import Goldberg.DerivativeBounds.ModeSumReal
import Goldberg.Monodromy.TraceNumeric

/-! Analytic data needed for the full derivative estimate. -/
noncomputable section
namespace Goldberg.Annular
open Set

/-- Coefficients of the positive powers of w and the positive powers of J/w.
The normalization circle is the middle circle. -/
def phiCoeff (Φ : ℂ → ℂ) (J : ℝ) (pos : Bool) (j : ℕ) : ℂ :=
  circularLaurentCoeff Φ (Real.sqrt J) (signedIndex pos j) /
    (if pos then 1 else (J:ℂ)^j)

def Envelope (Φ : ℂ → ℂ) (J U C a b c d : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j →
    ‖phiCoeff Φ J true j‖ ≤ amplitude C U a b j ∧
    ‖phiCoeff Φ J false j‖ ≤ amplitude C U c d j

/-- f is a fixed covering composed with a degree-one annular lift.
No statement about the derivative of its disk factor occurs here. -/
def Presentation (f : ℂ → ℂ) (n : ℕ) (J C a b c d : ℝ) : Prop :=
  ∃ L Φ : ℂ → ℂ,
    (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → DifferentiableAt ℂ L z) ∧
    (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1) ∧
    (∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ w) ∧
    (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 →
      f z = (z * Complex.exp (L z)) ^ n * Complex.exp (Φ (z * Complex.exp (L z)))) ∧
    Envelope Φ J 0.7 C a b c d

end Goldberg.Annular
