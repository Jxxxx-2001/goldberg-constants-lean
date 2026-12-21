import Goldberg.SurgeryMotion
import Goldberg.MinVariation

/-! The seam problem sufficient for the penalized argument. Its hypotheses
involve a chart and a holomorphic filling but no moving roots or optimality. -/
namespace Goldberg.Surgery

def HasDeformations (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ d : ℂ × ℂ, ∃ D : Set ℂ, ∃ φ : ℝ × ℂ → ℂ, Deformation f c d D φ

variable {f : ℂ → ℂ} {c a b s : ℂ}

theorem HasDeformations.motions (h : HasDeformations f c) (hf : Triple f a b s) :
    Motions a b s c := by
  intro d
  obtain ⟨D,φ,hh⟩ := h d
  exact hh.triple hf

theorem HasDeformations.exclude (h : HasDeformations f c) (hf : Triple f a b s)
    (hm : Minimizes f a b) (hr : radius f ≤ 0.0255) (hc : ‖c‖ < radius f)
    (hcrit : ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖) : False :=
  split_impossible hf hm hr hc hcrit (h.motions hf)

end Goldberg.Surgery
