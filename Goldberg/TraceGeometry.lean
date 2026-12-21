import Goldberg.TraceNumeric
import Goldberg.AnnularCircle
import Goldberg.Profile
import Mathlib.Tactic.FieldSimp

/-! Numerical and energy consequences of the geometric annulus constructions. -/
noncomputable section
namespace Goldberg
open Real Set Words

theorem gaps (a : Fin 7 → ℝ) (ha : ∑ i, a i = π) : π^2 ≤ 7 * ∑ i, (a i)^2 := by
  have h : 0 ≤ ∑ i, ((a i)^2 - 2 * (π/7) * a i + (π/7)^2) :=
    Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (a i - π/7)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem energy_gap {L ℓ : ℝ} (hL : 0 < L) (hl : 0 < ℓ)
    (a : Fin 7 → ℝ) (ha : ∑ i, a i = π)
    (he : 2*π/L ≤ 2*π/ℓ - 3*(∑ i, (a i)^2)/(8*ℓ^2)) :
    ℓ + 3*π/112 ≤ L := by
  have h' : 2*π/L ≤ 2*π/ℓ - 3*(π^2/7)/(8*ℓ^2) := by
    apply he.trans
    have g : π^2/7 ≤ ∑ i, (a i)^2 := by linarith [gaps a ha]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left g (by norm_num)) (by positivity)) _
  have hpi := pi_pos
  have hx : ℓ^2 ≤ L * (ℓ - 3*π/112) := by
    field_simp at h'
    linarith
  have hle : ℓ ≤ L := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith [mul_pos hpi hL]
  apply le_of_mul_le_mul_left _ hl
  nlinarith [mul_le_mul_of_nonneg_left hle hpi.le]

/-- The open geometric input at absolute trace 14. Zero-width gaps may pad the tuple. -/
def StarEnergy : Prop :=
  ∃ (a : Fin 7 → ℝ) (L : ℝ), 0 < L ∧ (∑ i, a i) = π ∧
    innerRadius 7 ≤ exp (-L) ∧
    let ℓ := -log 0.0255
    2*π/L ≤ 2*π/ℓ - 3*(∑ i, (a i)^2)/(8*ℓ^2)

theorem no_star : ¬ StarEnergy := by
  rintro ⟨a,L,hL,ha,hJ,he⟩
  have h := energy_gap hL
    (neg_pos.mpr (Real.log_neg (by norm_num : (0:ℝ)<0.0255) (by norm_num))) a ha he
  apply seven_cut.not_ge
  calc
    _ ≤ exp (-L) * exp (3*π/112) := mul_le_mul_of_nonneg_right hJ (exp_pos _).le
    _ ≤ exp (log 0.0255) := by rw [← exp_add, exp_le_exp]; linarith
    _ = 0.0255 := exp_log (by norm_num)

def AnnulusLift (K : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → DifferentiableAt ℂ L z) ∧
    ∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo (innerRadius K) 1

theorem lift_trace {w : Runs}
    (h : AnnulusLift ((runMatrix w).trace.natAbs / (2:ℝ))) :
    (runMatrix w).trace.natAbs ≤ 14 := by
  obtain ⟨L,hL,hG⟩ := h
  have hj := Annular.innerRadius_le_of_lift (by norm_num : (0:ℝ)<0.0255)
    (by norm_num) (exp_pos _) hL hG
  apply trace_le_fourteen
  by_contra! he
  have ht : (18:ℝ) ≤ (runMatrix w).trace.natAbs := by exact_mod_cast he
  exact (nine_cut (K := (runMatrix w).trace.natAbs/(2:ℝ)) (by linarith)).not_ge hj

end Goldberg
