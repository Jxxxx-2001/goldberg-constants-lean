import Goldberg.Minimization.Attainment
import Goldberg.Definitions.Double
import Goldberg.Variation.MinVariation
import Goldberg.Variation.SurgeryMotion
import Goldberg.DerivativeBounds.CriticalReduce

noncomputable section
namespace Goldberg
open Set
variable {μ : ℝ} {f h : ℂ → ℂ} {a b s : ℂ}

def BoundsSplit : Prop :=
  ∀ {f : ℂ → ℂ} {a b s : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    Critical.SplitBound f a b

def LocalSurgery : Prop :=
  ∀ {f : ℂ → ℂ} {a b s c : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    ‖c‖ < radius f → deriv f c = 0 → c ≠ a → c ≠ b → c ≠ s →
      ∀ d, ∃ D φ, Surgery.Deformation f c d D φ

end Goldberg
