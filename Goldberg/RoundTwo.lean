import Goldberg.RadiusMinimum
import Goldberg.NodeConnection
import Goldberg.ModeSumVerified

/-! Unconditional attainment and profile reduction. Rigidity and the exact value
follow from the two hypotheses in the reduction below. -/
noncomputable section
namespace Goldberg

theorem derivative_bounds : BoundsSplit ∧ BoundsThree :=
  Node.bounds Annular.lambdaTheta

theorem A₂_attained : ∃ f a b s, Triple f a b s ∧ radius f = A₂ :=
  attained_of_three derivative_bounds.2

theorem A₂_pos : 0 < A₂ := by
  obtain ⟨f,a,b,s,ht,he⟩ := A₂_attained
  exact ht.radius_pos.trans_eq he

theorem A₂_interval : 0 < A₂ ∧ A₂ ≤ μ₂ ∧ μ₂ < 0.0253 :=
  ⟨A₂_pos,candidate_upper,μ₂_lt_cutoff⟩

theorem admissible_profile {f : ℂ → ℂ} (hf : Admissible f) (hr : radius f ≤ 0.0255) :
    (∃ a b s, Triple f a b s) ∨ (∃ a b s, Triple (swap f) a b s) :=
  small_admissible derivative_bounds.2 hf hr

theorem minimizer_profile {f : ℂ → ℂ} (hf : Admissible f) (hr : radius f = A₂) :
    (∃ a b s, Triple f a b s) ∨ (∃ a b s, Triple (swap f) a b s) :=
  admissible_profile hf (by linarith [A₂_lt_cutoff])

theorem critical_point {f : ℂ → ℂ} {a b s : ℂ}
    (ht : Triple f a b s) (hab : a ≠ b) (hr : radius f ≤ 0.0255) :
    ∃ c : ℂ, ‖c‖ < radius f ∧ deriv f c = 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ s ∧
      ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ :=
  Critical.split_data ht hab hr (derivative_bounds.1 ht hab hr)

theorem goldberg_of_two_inputs (peripheral : Outer.PeripheralProduct)
    (seam : SeamConstruction) : GoldbergConjecture :=
  goldberg_of_six_inputs candidate_exists (Outer.peripheral_of_product peripheral)
    Outer.geometry derivative_bounds.2 derivative_bounds.1 seam

theorem exact_value_of_two_inputs (peripheral : Outer.PeripheralProduct)
    (seam : SeamConstruction) : A₂ = μ₂ := by
  obtain ⟨_,_,hc⟩ := goldberg_of_two_inputs peripheral seam
  exact hc.value.trans hc.intrinsic.symm

end Goldberg
#print axioms Goldberg.A₂_interval
#print axioms Goldberg.A₂_attained
#print axioms Goldberg.admissible_profile
#print axioms Goldberg.critical_point
#print axioms Goldberg.goldberg_of_two_inputs
