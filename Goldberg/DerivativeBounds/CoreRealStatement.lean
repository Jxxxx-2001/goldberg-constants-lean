import Goldberg.DerivativeBounds.ModeSumReal

/-! Real interpretation of a certificate row, before choosing a Fourier lift. -/
noncomputable section
namespace Goldberg.Cert
open Annular

def RowEstimate (r R U t C m a b c d goal : ℝ) (N D : ℕ) (B ξ : ℝ) : Prop :=
  ∃ P S E up un : ℝ,
    0 < r ∧ 0 < R ∧ 0 < U ∧ 0 < t ∧ 0 < C ∧
    0 < P ∧ 0 < S ∧ 0 < E ∧ 0 < up ∧ 0 < un ∧
    r < R ∧ 2 * R < t ∧ t < 1 ∧ up*E/U < 1 ∧ un*E/U < 1 ∧
    2 * (ξ + r * (B - ξ)) / (1 - r^2) ≤ P ∧
    2 * (B - ξ + r * ξ) / (1 - r^2) ≤ S ∧
    Real.exp (P*t/(1-t) + S*r/(t-r)) ≤ E ∧
    t * Real.exp (-ξ) ≤ up ∧ r/t * Real.exp (ξ-B) ≤ un ∧
    m * P / (1-R)^2 + sideBound r R U t C P S E up N D true a b +
      sideBound r R U t C P S E un N D false c d < goal

end Goldberg.Cert
