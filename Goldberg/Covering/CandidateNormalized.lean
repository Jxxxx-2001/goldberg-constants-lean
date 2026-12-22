import Goldberg.Covering.BarrierRealSymmetric

/-! Three boundary markings for a conformal chart between the two Jordan
domains. The order of the two real endpoints need not be specified. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric
open scoped ComplexConjugate

structure PairedChart (U : Set ℂ) (e a : ℂ) (f : ℂ → ℂ) : Prop extends SymmetricChart U e f where
  at_pair : f a = 1 ∨ f a = -1

structure NormalizedLens (a : ℝ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (closure lens)
  holo : DifferentiableOn ℂ g lens
  interior : BijOn g lens upperDisk
  closed : BijOn g (closure lens) (closure upperDisk)
  edge : BijOn g (frontier lens) (frontier upperDisk)
  mark : g 0 = I
  symm : ∀ z ∈ closure lens, g (-conj z) = -conj (g z)
  at_pair : g a = 1 ∨ g a = -1

end Goldberg.Barrier
