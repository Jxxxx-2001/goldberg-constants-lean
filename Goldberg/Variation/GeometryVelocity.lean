import Goldberg.Variation.Geometry

open scoped ComplexConjugate

noncomputable section

namespace Goldberg.Geometry

/-- Infinitesimal change of coordinates from the local surgery. -/
def V (p c : ℂ) (d : ℂ × ℂ) : ℂ :=
  d.1 - conj d.1 * p^2 + d.2 / (p-c) - conj d.2 * p^3 / (1 - conj c * p)

variable {a b s c p : ℂ} {u v w r : ℝ}

end Goldberg.Geometry

end
