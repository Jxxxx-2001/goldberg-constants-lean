import Goldberg.CriticalCount
import Goldberg.Frontier
import Goldberg.GeometryOrder
import Goldberg.OriginalConclusion
import Goldberg.TwoPointEquality
import Goldberg.TwoPointTrace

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

private theorem compare_data {U V : ℂ → ℝ} (u : DirichletData U) (v : DirichletData V)
    (z : ℂ) (hz : z ∈ Q) : U z ≤ V z := by
  have hb : ∀ w ∈ walls, w ∉ Q → (U - V) w ≤ 0 := by
    intro w hw hn
    rw [Pi.sub_apply, sub_nonpos]
    by_cases ha : w.re = 0
    · rw [u.axis w hw ha, v.axis w hw ha]
    by_cases hr : w.re = 2
    · rw [u.right w hw hr, v.right w hw hr]
    by_cases ht : (tau w).re = 2
    · rw [u.circle w hw ht, v.circle w hw ht]
    have hw' := lt_of_le_of_ne hw.2.1.1 (Ne.symm ha)
    have hpos : 0 < (tau w).re := by
      rw [tau, div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, inv_re]
      exact mul_pos (by norm_num) (div_pos hw' (normSq_pos.mpr hw.1))
    exact (hn ⟨⟨hw', lt_of_le_of_ne hw.2.1.2 hr⟩,
      ⟨hpos, lt_of_le_of_ne hw.2.2.2 ht⟩⟩).elim
  exact sub_nonpos.mp (comparison_Q (u.cont.sub v.cont) (u.harmonic.sub v.harmonic)
    (fun w hw => (sub_le_self _ (v.nonneg w hw)).trans (u.bounded w hw)) hb z hz)

theorem DirichletData.unique_on_Q {U V : ℂ → ℝ} (u : DirichletData U)
    (v : DirichletData V) : Set.EqOn U V Q :=
  fun z hz => le_antisymm (compare_data u v z hz) (compare_data v u z hz)

end Barrier
open Barrier

/-- The Dirichlet problem has a solution and every solution gives A₂. -/
theorem A₂_harmonic_formula :
    (∃ U, DirichletData U) ∧
    ∀ U, DirichletData U → A₂ = Real.tan (Real.pi / 4 * (1 - U rootTwo)) := by
  obtain ⟨g, hg⟩ := exists_normalized_lens
  obtain ⟨μ, hp, hm, chart⟩ := hg.right
  obtain ⟨h, hc⟩ := chart.canonical hp hm
  have hv := chart.h.dirichlet hp hm
  refine ⟨⟨_, hv⟩, ?_⟩
  intro U hu
  rw [hu.unique_on_Q hv rootTwo_mem, harmonicValue_fold,
    foldUpper_pos (show 0 ≤ rootTwo.im by simp [rootTwo]), chart.h.center,
    center_angle hp hm, Real.tan_arctan, A₂_eq_μ₂, hc.intrinsic]

end Goldberg

#print axioms Goldberg.A₂_harmonic_formula
