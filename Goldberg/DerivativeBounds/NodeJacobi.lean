import Goldberg.DerivativeBounds.NodeThetaLattice

/-! Jacobi's quartic theta identity. The three duplication formulas follow
by splitting absolutely convergent lattice sums into their two cosets. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

variable {τ : ℂ}

private theorem im_double (hτ : 0 < τ.im) : 0 < (2*τ).im := by
  rw [two_mul,add_im]
  exact add_pos hτ hτ

theorem duplicate_three (hτ : 0 < τ.im) :
    jacobiTheta τ ^ 2 = jacobiTheta (2*τ) ^ 2 + halfTheta (2*τ) ^ 2 := by
  have hi := integral_series (im_double hτ)
  have hh := half_series (im_double hτ)
  apply square_split (integral_series hτ)
  · rw [sq]
    refine (product_sum hi hi).congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm]
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  · rw [sq]
    refine (product_sum hh hh).congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm,halfTerm]
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring

theorem duplicate_four (hτ : 0 < τ.im) :
    jacobiTheta (τ+1) ^ 2 = jacobiTheta (2*τ) ^ 2 - halfTheta (2*τ) ^ 2 := by
  have hi := integral_series (im_double hτ)
  have hh := half_series (im_double hτ)
  rw [sub_eq_add_neg]
  apply square_split (integral_series (τ := τ+1) (by simpa using hτ))
  · rw [sq]
    refine (product_sum hi hi).congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm]
    rw [← exp_add,← exp_add,exp_eq_exp_iff_exists_int]
    refine ⟨k^2+l^2, ?_⟩
    push_cast
    ring
  · rw [sq]
    refine (product_sum hh hh).neg.congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm,halfTerm]
    rw [← exp_add,← exp_add,← exp_add_pi_mul_I,exp_eq_exp_iff_exists_int]
    refine ⟨k^2+l^2+k+l, ?_⟩
    push_cast
    ring

theorem duplicate_two (hτ : 0 < τ.im) :
    halfTheta τ ^ 2 = 2 * (halfTheta (2*τ) * jacobiTheta (2*τ)) := by
  have hi := integral_series (im_double hτ)
  have hh := half_series (im_double hτ)
  rw [two_mul]
  apply square_split (half_series hτ)
  · refine (product_sum hh hi).congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm,halfTerm]
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  · have hi' : HasSum (fun k : ℤ => integralTerm (2*τ) (k+1)) (jacobiTheta (2*τ)) :=
      (Equiv.addRight (1:ℤ)).hasSum_iff.mpr hi
    rw [mul_comm (halfTheta _)]
    refine (product_sum hi' hh).congr_fun ?_
    rintro ⟨k,l⟩
    dsimp only [integralTerm,halfTerm]
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring

theorem jacobi_identity (hτ : 0 < τ.im) :
    jacobiTheta τ ^ 4 = halfTheta τ ^ 4 + jacobiTheta (τ+1) ^ 4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul (halfTheta τ),pow_mul (jacobiTheta (τ+1)),
    duplicate_three hτ,duplicate_four hτ,duplicate_two hτ]
  ring

end Goldberg.Node
