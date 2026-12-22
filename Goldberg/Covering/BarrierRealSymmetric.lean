import Goldberg.Covering.BarrierRealLens
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

/-! Normalized disc charts respecting reflection in the imaginary axis. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric
open scoped ComplexConjugate

def upperDisk := {z : ℂ | 0 < z.im ∧ normSq z < 1}

structure SymmetricChart (U : Set ℂ) (e : ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (closure U)
  holo : DifferentiableOn ℂ f U
  interior : BijOn f U (ball 0 1)
  closed : BijOn f (closure U) (closedBall 0 1)
  edge : BijOn f (frontier U) (sphere 0 1)
  mark : f e = I
  symm : ∀ z ∈ closure U, f (-conj z) = -conj (f z)

end Goldberg.Barrier
