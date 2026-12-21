import Goldberg.TwoPoint

open Complex Set Metric

namespace Goldberg.TwoPoint

/-- Equality also forces the two preimages to be diametrically opposite. -/
theorem antipodes_of_radius_eq {ψ : ℂ → ℂ} {μ : ℝ} {a s : ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1))
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hpa : ψ a = -(μ:ℂ)) (hps : ψ s = (μ:ℂ)) (hr : max ‖a‖ ‖s‖ = μ) :
    a = -s ∧ ‖a‖ = μ ∧ ‖s‖ = μ := by
  obtain ⟨u,hu,he⟩ := rotation_of_radius_eq hd hm ha hs hμ hμ1 hpa hps hr
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have he' : u*a = u*(-s) := calc
    u*a = ψ a := (he ha).symm
    _ = -ψ s := by rw [hpa,hps]
    _ = u*(-s) := by rw [mul_neg, he hs]
  have hap := mul_left_cancel₀ hu₀ he'
  simpa [hap] using (show a = -s ∧ max ‖a‖ ‖s‖ = μ ∧ max ‖a‖ ‖s‖ = μ from ⟨hap,hr,hr⟩)

end Goldberg.TwoPoint
