import Goldberg.Minimization.RadiusMinimum
import Goldberg.DerivativeBounds.NodeConnection
import Goldberg.DerivativeBounds.ModeSumVerified

noncomputable section
namespace Goldberg

theorem derivative_bounds : BoundsSplit ∧ BoundsThree :=
  Node.bounds Annular.lambdaTheta

theorem critical_point {f : ℂ → ℂ} {a b s : ℂ}
    (ht : Triple f a b s) (hab : a ≠ b) (hr : radius f ≤ 0.0255) :
    ∃ c : ℂ, ‖c‖ < radius f ∧ deriv f c = 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ s ∧
      ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ :=
  Critical.split_data ht hab hr (derivative_bounds.1 ht hab hr)

end Goldberg
