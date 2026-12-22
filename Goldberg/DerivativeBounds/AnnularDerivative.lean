import Goldberg.DerivativeBounds.AnnularProjection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

open scoped BigOperators

namespace Goldberg.Annular

/-- Positive projection of a monomial normalized at radius `t`. -/
noncomputable def projectedMonomial (t : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  if 0 < k then (z / (t : ℂ)) ^ k.toNat else 0

theorem hasDerivAt_projectedMonomial (t : ℝ) (k : ℤ) (z : ℂ) :
    HasDerivAt (projectedMonomial t k) (projectedMonomialDeriv t k z) z := by
  change HasDerivAt (fun w ↦ if 0 < k then (w / (t : ℂ)) ^ k.toNat else 0)
    (projectedMonomialDeriv t k z) z
  by_cases hk : 0 < k
  · have h := ((hasDerivAt_id z).div_const (t : ℂ)).pow k.toNat
    simpa [projectedMonomial, projectedMonomialDeriv, hk, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using! h
  · simpa [projectedMonomial, projectedMonomialDeriv, hk] using hasDerivAt_const z (0 : ℂ)

theorem hasDerivAt_projectedSeries {ι : Type*} {t : ℝ} {z : ℂ}
    (k : ι → ℤ) (c : ι → ℂ) (hc : Summable (fun i ↦ ‖c i‖))
    (ht : 0 < t) (hz : ‖z‖ < t / 2) :
    HasDerivAt (fun w ↦ ∑' i, c i * projectedMonomial t (k i) w)
      (∑' i, c i * projectedMonomialDeriv t (k i) z) z := by
  let s : Set ℂ := Metric.ball 0 (t / 2)
  have hz' : z ∈ s := by simpa [s, Metric.mem_ball, dist_zero_right] using hz
  have hnorm (w : ℂ) (hw : w ∈ s) : ‖w‖ ≤ t / 2 := by
    exact (show ‖w‖ < t / 2 by simpa [s, Metric.mem_ball, dist_zero_right] using hw).le
  have hderiv (i : ι) (w : ℂ) (hw : w ∈ s) :
      ‖c i * projectedMonomialDeriv t (k i) w‖ ≤ ‖c i‖ * (1 / t) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_projectedMonomialDeriv_le ht (hnorm w hw) (k i)).trans
    apply div_le_div_of_nonneg_right _ ht.le
    apply projectionWeight_le_one (by positivity)
    field_simp; rfl
  have hval (i : ι) (w : ℂ) (hw : w ∈ s) : ‖c i * projectedMonomial t (k i) w‖ ≤ ‖c i‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    by_cases hk : 0 < k i
    · simp only [projectedMonomial, hk, ite_true, norm_pow, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      apply pow_le_one₀ (by positivity)
      exact (div_le_one ht).mpr ((hnorm w hw).trans (by linarith))
    · simp [projectedMonomial, hk]
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun (F : Finset ι) (w : ℂ) ↦ ∑ i ∈ F, c i * projectedMonomial t (k i) w)
    (Metric.isOpen_ball (x := 0) (ε := t / 2))
    (tendstoUniformlyOn_tsum (hc.mul_right (1 / t)) hderiv) ?_ ?_ hz'
  · exact Filter.Eventually.of_forall fun F w _ ↦
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_projectedMonomial t (k i) w).const_mul (c i)
  · exact fun w hw ↦ (tendstoUniformlyOn_tsum hc hval).tendsto_at hw

end Goldberg.Annular
