import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The three interior evaluations. The inputs c are real Fourier coefficients
on the normalized center circle. Negative powers use integer exponents. -/
noncomputable section
namespace Goldberg.Node

def sample (c : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (c k : ℂ) * z^k

def recover (c : ℤ → ℝ) (ζ : ℂ) (n : ℤ) : ℝ :=
  c 0 + (2/5)*((sample c ζ * (ζ^(-n)-1)).re +
    (sample c (ζ^2) * ((ζ^2)^(-n)-1)).re)

def error (w : ℝ) (n : ℤ) : ℝ :=
  66 * (w^(5+n).toNat + w^(5-n).toNat + 2*w^5) / (1-w^5)

end Goldberg.Node
