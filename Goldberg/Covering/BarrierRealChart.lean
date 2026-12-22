import Goldberg.Covering.BarrierRealDomain
import Goldberg.Covering.BarrierRealCenter

/-! Analytic data of the closed right-hand fundamental polygon in the
upper half-plane. The values on the real edge belong only to the continuous
extension. The cusp endpoints 0 and ∞ are excluded. -/
noncomputable section
namespace Goldberg.Barrier
open Set Complex

def upperQ : Set ℂ := Q ∩ {z : ℂ | 0 < z.im}
def closedUpperQ : Set ℂ := walls ∩ {z : ℂ | 0 ≤ z.im}

/-- Only one-sided chart data are used for the estimate, not injectivity,
surjectivity, a harmonic measure formula or a bound on the unknown radius. -/
structure MarkedChart (μ : ℝ) (q : ℂ → ℂ) : Prop where
  continuous : ContinuousOn q closedUpperQ
  analytic : AnalyticOnNhd ℂ q upperQ
  upper : ∀ z ∈ Q, 0 ≤ z.im → 0 < (q z).im
  base : ∀ z ∈ Q, z.im = 0 → ‖q z‖ = 1
  center : q rootTwo = I
  axis : ∀ z ∈ closedUpperQ, z.re = 0 →
    (q z).im = 0 ∧ |(q z).re| < μ
  outer : ∀ z ∈ closedUpperQ, z.re = 2 ∨ (tau z).re = 2 →
    (q z).im = 0 ∧ μ < |(q z).re| ∧ |(q z).re| ≤ 1

end Goldberg.Barrier
