import Goldberg.DerivativeBounds.NodePolynomial

/-! The five-point transform uses these two evaluations. All error budgets
include the displacement of the nome, the series tail, and the displacement
of the derivative prefactor. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

theorem approxTheta_stable {q z : ℂ} (hq : ‖q-z‖ ≤ 0.00000001) (hz : ‖z‖ ≤ 0.099) :
    ‖approxTheta q ^ 4 - approxTheta z ^ 4‖ ≤ 0.00000044 := by
  have hq' : ‖q‖ ≤ 0.1 := by linarith [norm_sub_norm_le q z]
  have hz' : ‖z‖ ≤ 0.1 := by linarith
  have h9 : ‖q^9-z^9‖ ≤ 0.1^9 + 0.1^9 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    gcongr
  have h4 := fourth_error hq hq' hz'
  have hh : ‖approxTheta q - approxTheta z‖ ≤ 0.000000025 := by
    rw [show approxTheta q - approxTheta z = 2*((q-z)+(q^4-z^4)+(q^9-z^9))
      by unfold approxTheta; ring, norm_mul, Complex.norm_two]
    linarith [norm_add_le (q-z) (q^4-z^4),norm_add_le ((q-z)+(q^4-z^4)) (q^9-z^9)]
  have hu := approxTheta_norm (q := q) (by linarith)
  have hv := approxTheta_norm (q := z) (by linarith)
  exact (fourth_error hh hu hv).trans (by norm_num)

theorem product_error {q z T S R D : ℂ} (hq : ‖q-z‖ ≤ 0.00000001)
    (hz : ‖z‖ ≤ 0.099) (hT : ‖T-S‖ ≤ 0.00000001) (hS : ‖S‖ ≤ 5.5)
    (hR : ‖R - approxTheta q ^ 4‖ ≤ 0.00000016)
    (hD : ‖S * approxTheta z ^ 4 - D‖ ≤ 0.000001) :
    ‖T * R - D‖ ≤ 0.000005 := by
  have h₁ : ‖R - approxTheta z ^ 4‖ ≤ 0.0000006 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (approxTheta q^4) _).trans ?_
    linarith [approxTheta_stable hq hz]
  have h₂ : ‖approxTheta z ^ 4‖ ≤ 7 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (approxTheta_norm (q := z) (by linarith)) 4).trans
      (by norm_num)
  have h₃ : ‖T‖ ≤ 6 := by linarith [norm_sub_norm_le T S]
  rw [show T * R - D = T*(R - approxTheta z^4) + (T-S)*approxTheta z^4 +
    (S * approxTheta z ^ 4 - D) by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hD).trans ?_
  rw [norm_mul,norm_mul]
  refine le_trans (b := 6*0.0000006 + 0.00000001*7 + 0.000001) ?_ (by norm_num)
  gcongr

set_option maxHeartbeats 500000 in
theorem node_general {τ q z T S A B : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q-z‖ ≤ 0.00000001) (hT : ‖T-S‖ ≤ 0.00000001)
    (hz : ‖z‖ ≤ 0.099) (hS : ‖S‖ ≤ 5.5)
    (hA : ‖S * approxTheta (-z) ^ 4 - A‖ ≤ 0.000001)
    (hB : ‖-S * approxTheta z ^ 4 - B‖ ≤ 0.000001) :
    ‖T * jacobiTheta (τ+1) ^ 4 - A‖ ≤ 0.000005 ∧
    ‖-T * jacobiTheta τ ^ 4 - B‖ ≤ 0.000005 := by
  have hm : ‖q‖ ≤ 0.3 := by linarith [norm_sub_norm_le q z]
  constructor
  · exact product_error (q := -q) (z := -z) (T := T) (S := S) (R := jacobiTheta (τ+1) ^ 4)
      (by rw [neg_sub_neg,norm_sub_rev]; exact hq) (by rw [norm_neg]; exact hz)
      hT hS (theta_add_one_fourth_approx hτ he hm) hA
  · exact product_error (q := q) (z := z) (T := -T) (S := -S) (R := jacobiTheta τ ^ 4)
      hq hz (by rw [neg_sub_neg,norm_sub_rev]; exact hT) (by rw [norm_neg]; exact hS)
      (theta_fourth_approx hτ he hm) hB

theorem node_a {τ q T : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q-qa‖ ≤ 0.00000001) (hT : ‖T-Ta‖ ≤ 0.00000001) :
    ‖T * jacobiTheta (τ+1) ^ 4 - D₁a‖ ≤ 0.000005 ∧
    ‖-T * jacobiTheta τ ^ 4 - D₃a‖ ≤ 0.000005 := by
  refine node_general hτ he hq hT ?_ ?_ center₁a center₃a
  · have h : ‖qa‖^2 ≤ (0.099:ℝ)^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      norm_num [qa]
    nlinarith
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [Ta]

theorem node_b {τ q T : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q-qb‖ ≤ 0.00000001) (hT : ‖T-Tb‖ ≤ 0.00000001) :
    ‖T * jacobiTheta (τ+1) ^ 4 - D₁b‖ ≤ 0.000005 ∧
    ‖-T * jacobiTheta τ ^ 4 - D₃b‖ ≤ 0.000005 := by
  refine node_general hτ he hq hT ?_ ?_ center₁b center₃b
  · have h : ‖qb‖^2 ≤ (0.099:ℝ)^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      norm_num [qb]
    nlinarith
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [Tb]

end Goldberg.Node
