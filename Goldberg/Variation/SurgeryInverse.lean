import Goldberg.Variation.SurgeryMultipliers
import Goldberg.Variation.SurgeryInverseFactor

/-! Reduction of normalized substitutions to ordinary holomorphic
composition near a coordinate and a single simple pole multiplier. -/
noncomputable section
open Metric Set
namespace Goldberg.Surgery.TraceSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r R : ℝ} {f : ℂ → ℂ}
variable (T : TraceSpace E c ρ r)

theorem inverseDerivative (hm : T.Multipliers) (hV : T.Compositions (ball c R))
    (hp : 0 < ρ) (hρ : ρ < r) (hr : r < R) (hR : ‖c‖ + R < 1)
    (hf : DifferentiableOn ℂ f disk)
    (hd : ∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0) : T.InverseDerivative f := by
  obtain ⟨n,g,hg,he⟩ := inverse_derivative_factor (hp.trans (hρ.trans hr)) hR hf hd
  obtain ⟨u,hu⟩ := T.composition_value (hV g hg)
  obtain ⟨A,hA⟩ := hm u
  obtain ⟨D,hD⟩ := T.pole_multiplier hm n
  refine ⟨A.comp D,fun v w hw => ?_⟩
  have hne : w ≠ c := by
    intro h
    exact hw.1.2 (h.symm ▸ mem_closedBall_self hp.le)
  have hh := he w (ball_subset_ball hr.le hw.2) hne
  rw [ContinuousLinearMap.comp_apply,hA _ w hw,hu w hw,hD v w hw,
    ← mul_assoc (g w),← mul_assoc (deriv f w),hh,one_mul]

theorem substitutions (hm : T.Multipliers) (hU : T.Compositions disk)
    (hV : T.Compositions (ball c R)) (hp : 0 < ρ) (hρ : ρ < r)
    (hr : r < R) (hR : ‖c‖ + R < 1) (hf : DifferentiableOn ℂ f disk)
    (hd : ∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0) : T.Substitutions f :=
  T.substitutions_of_compositions hU (T.inverseDerivative hm hV hp hρ hr hR hf hd)

end Goldberg.Surgery.TraceSpace
