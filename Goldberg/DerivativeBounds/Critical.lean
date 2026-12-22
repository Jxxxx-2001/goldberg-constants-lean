import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Radial logarithmic derivatives and exclusion of critical points. -/
namespace Goldberg.Critical

open Complex Filter Metric
open scoped Topology
noncomputable section

/-- The radial contribution from an individual zero is at least one half,
even when the two radii coincide. -/
theorem half_le_re_div_sub {a z : ℂ} (ha : ‖a‖ ≤ ‖z‖) (hz : z ≠ a) :
    1 / 2 ≤ (z / (z - a)).re := by
  have h : normSq a ≤ normSq z := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [div_re, ← add_div, le_div_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr hz))]
  simp only [normSq_apply, sub_re, sub_im] at h ⊢
  linarith

/-- A factorization on the unit disc, with repeated marks allowed. -/
def Factored {n : ℕ} (f g : ℂ → ℂ) (a : Fin n → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → f z = (∏ i, (z - a i)) * exp (g z)

variable {n : ℕ} {f g : ℂ → ℂ} {a : Fin n → ℂ} {z : ℂ}

theorem Factored.eventuallyEq (hf : Factored f g a) (hz : ‖z‖ < 1) :
    f =ᶠ[𝓝 z] fun w ↦ (∏ i, (w - a i)) * exp (g w) := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with w hw
  exact hf w hw

theorem Factored.radial (hf : Factored f g a) (hz : ‖z‖ < 1)
    (hg : DifferentiableAt ℂ g z) (hne : ∀ i, z ≠ a i) :
    z * logDeriv f z = (∑ i, z / (z - a i)) + z * deriv g z := by
  have hid : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (fun w ↦ w - a i) z :=
    fun i _ ↦ differentiableAt_id.sub_const (a i)
  have hn : ∀ i ∈ Finset.univ, z - a i ≠ 0 := fun i _ ↦ sub_ne_zero.mpr (hne i)
  have hp : DifferentiableAt ℂ (fun w ↦ ∏ i, (w - a i)) z :=
    DifferentiableAt.fun_finsetProd (f := fun i w ↦ w - a i) hid
  rw [(logDeriv_congr_nhds (hf.eventuallyEq hz)).eq_of_nhds,
    logDeriv_fun_mul (f := fun w ↦ ∏ i, (w - a i)) (g := fun w ↦ exp (g w)) z
      (Finset.prod_ne_zero_iff.mpr hn) (exp_ne_zero _) hp hg.cexp,
    logDeriv_fun_prod (f := fun i w ↦ w - a i) hn hid, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [logDeriv_apply, ((hasDerivAt_id' z).sub_const (a i)).deriv, mul_one_div]
  · rw [logDeriv_apply, hg.hasDerivAt.cexp.deriv]
    exact congrArg (z * ·) ((div_eq_iff (exp_ne_zero _)).mpr (mul_comm _ _))

/-- Positivity of the radial logarithmic derivative away from the marked points. -/
theorem Factored.radial_pos (hf : Factored f g a) (hz : ‖z‖ < 1)
    (hg : DifferentiableAt ℂ g z) (ha : ∀ i, ‖a i‖ ≤ ‖z‖)
    (hne : ∀ i, z ≠ a i) (hsmall : ‖z‖ * ‖deriv g z‖ < (n : ℝ) / 2) :
    0 < (z * logDeriv f z).re := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ half_le_re_div_sub (ha i) (hne i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hneg := (abs_le.mp (abs_re_le_norm (z * deriv g z))).1
  rw [norm_mul] at hneg
  rw [hf.radial hz hg hne, add_re, re_sum]
  linarith

theorem Factored.deriv_ne_zero (hf : Factored f g a) (hz : ‖z‖ < 1)
    (hg : DifferentiableAt ℂ g z) (ha : ∀ i, ‖a i‖ ≤ ‖z‖)
    (hne : ∀ i, z ≠ a i) (hsmall : ‖z‖ * ‖deriv g z‖ < (n : ℝ) / 2) :
    deriv f z ≠ 0 := by
  intro heq
  have hpos := hf.radial_pos hz hg ha hne hsmall
  simp [logDeriv_apply, heq] at hpos

variable {r R M : ℝ}

/-- Uniform criterion on an annulus, away from the original zeros. -/
theorem Factored.annulus (hf : Factored f g a) (ha : ∀ i, ‖a i‖ ≤ r)
    (hR : R < 1) (hM : R * M < (n : ℝ) / 2)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hb : ∀ w : ℂ, ‖w‖ ≤ R → ‖deriv g w‖ < M)
    (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) (hne : ∀ i, z ≠ a i) :
    deriv f z ≠ 0 := by
  apply hf.deriv_ne_zero (hz'.trans_lt hR)
    (hg z (mem_closedBall_zero_iff.mpr hz')).differentiableAt
    (fun i ↦ (ha i).trans hz) hne
  exact (mul_le_mul hz' (hb z hz').le (norm_nonneg _) ((norm_nonneg _).trans hz')).trans_lt hM

variable {b c : ℂ}

theorem pair_deriv {a : ℂ} (hf : ∀ w : ℂ, ‖w‖ < 1 → f w = (w-a)*(w-b)*exp (g w))
    (hc : ‖c‖ < 1) (hg : DifferentiableAt ℂ g c) :
    deriv f c = (2*c-a-b + (c-a)*(c-b)*deriv g c) * exp (g c) := by
  have he : f =ᶠ[𝓝 c] fun w ↦ (w-a)*(w-b)*exp (g w) := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hc)] with w hw
    exact hf w hw
  have hd := (((hasDerivAt_id' c).sub_const a).mul
    ((hasDerivAt_id' c).sub_const b)).mul hg.hasDerivAt.cexp
  rw [he.deriv_eq]
  refine hd.deriv.trans ?_
  simp only [Pi.mul_apply]
  ring

/-- This estimate only needs a pointwise derivative bound. -/
theorem split_ineq {a : ℂ} (hab : a ≠ b)
    (hf : ∀ w : ℂ, ‖w‖ < 1 → f w = (w-a)*(w-b)*exp (g w))
    (hc : ‖c‖ < 1) (hg : DifferentiableAt ℂ g c) (hb : ‖deriv g c‖ < 34)
    (hd : deriv f c = 0) :
    c ≠ a ∧ c ≠ b ∧ ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ := by
  rw [pair_deriv hf hc hg, mul_eq_zero] at hd
  have he := hd.resolve_right (exp_ne_zero _)
  have hca : c ≠ a := by
    rintro rfl
    apply hab
    apply sub_eq_zero.mp
    linear_combination he
  have hcb : c ≠ b := by
    rintro rfl
    apply hab
    apply sub_eq_zero.mp
    linear_combination -he
  refine ⟨hca, hcb, ?_⟩
  rw [eq_neg_of_add_eq_zero_left he, norm_neg, norm_mul _ (deriv g c), mul_comm]
  exact mul_lt_mul_of_pos_right hb
    (norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb)))

end
end Goldberg.Critical
