import Goldberg.Minimization.DirectMinimum

/-! An exact expression for the second Goldberg constant in terms of a
Dirichlet problem on a fixed domain. Neither the domain nor the boundary
values refer to an extremal function or to the covering parameter. -/

namespace Goldberg
namespace Barrier
open Complex

/-- Boundary values on the imaginary axis (zero) and the two reciprocal
sides (one). No values are prescribed at the ends 0 and ∞. -/
structure DirichletData (U : ℂ → ℝ) : Prop extends MeasureData U where
  bounded : ∀ z ∈ walls, U z ≤ 1
  axis : ∀ z ∈ walls, z.re = 0 → U z = 0

private theorem potential_inner {μ : ℝ} {z : ℂ} (hp : 0 < μ) (hm : μ < 1)
    (hz : z.im = 0) (hin : |z.re| < μ) : (potential μ z).re = 0 := by
  have hb := (hin.trans hm).le
  have h := regular_real hp hm hz hb hin.ne
  have he : arg (rotated μ z) = Real.pi / 2 := by
    rw [arg_eq_pi_div_two_iff]
    refine ⟨by simp [rotated_re, hz], ?_⟩
    rw [rotated_real_im μ hz, neg_pos]
    have ha : z.re ^ 2 - μ ^ 2 < 0 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    have hs : z.re ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
    have ht : 0 < 1 - μ ^ 2 * z.re ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg μ)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha ht) (normSq_pos.mpr h.den)
  rw [potential_re, he]
  have := Real.pi_pos
  field_simp
  ring

theorem MarkedChart.dirichlet {μ : ℝ} {q : ℂ → ℂ} (h : MarkedChart μ q)
    (hp : 0 < μ) (hm : μ < 1) : DirichletData (harmonicValue μ q) := by
  refine ⟨h.measure hp hm, ?_, ?_⟩
  · intro z hz
    rw [harmonicValue_fold]
    exact (h.regular hp hm _ (foldUpper_maps hz)).bounds.2
  · intro z hz ha
    have hzero : (foldUpper z).re = 0 := by simp [foldUpper, ha]
    obtain ⟨hi, hr⟩ := h.axis _ (foldUpper_maps hz) hzero
    rw [harmonicValue_fold]
    exact potential_inner hp hm hi hr

end Barrier
end Goldberg
