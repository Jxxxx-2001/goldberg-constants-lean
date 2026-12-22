import Goldberg.Variation.SurgeryReflection
import Mathlib.Analysis.SpecificLimits.Normed

/-! Reflection by a Neumann series in the endomorphism ring. Only the
action of the coordinate operator on scalar evaluations is needed. -/
noncomputable section
namespace Goldberg.Surgery
open Complex
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E]

def jumpInverse (c : ℂ) (D : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' k : ℕ, (conj c • D)^k

def jumpRatio (c : ℂ) (ρ : ℝ) (D : E →L[ℂ] E) : E →L[ℂ] E :=
  (ρ:ℂ) • (D * jumpInverse c D)

variable {c w : ℂ} {ρ : ℝ} {D : E →L[ℂ] E}

omit [CompleteSpace E] [Nontrivial E] in
private theorem strict_aux (hc : ‖c‖ < 1) (hd : ‖D‖ ≤ 1) :
    ‖conj c • D‖ < 1 := by
  rw [norm_smul,norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hc

omit [CompleteSpace E] in
theorem jumpRatio_norm (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1) (hd : ‖D‖ ≤ 1) :
    ‖jumpRatio c ρ D‖ < 1 := by
  have hc : ‖c‖ < 1 := by linarith
  have h := strict_aux hc hd
  have hi : ‖jumpInverse c D‖ ≤ (1 - ‖conj c • D‖)⁻¹ := by
    simpa only [jumpInverse,norm_one,sub_self,zero_add] using
      tsum_geometric_le_of_norm_lt_one (conj c • D) h
  have hl : (ρ + ‖c‖) * ‖D‖ < 1 :=
    (mul_le_of_le_one_right (by positivity) hd).trans_lt (by linarith)
  rw [jumpRatio,norm_smul,norm_real,Real.norm_of_nonneg hp.le]
  calc
    _ ≤ ρ * (‖D‖ * ‖jumpInverse c D‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hp.le
    _ ≤ ρ * (‖D‖ * (1 - ‖conj c • D‖)⁻¹) := by gcongr
    _ < 1 := by
      rw [← mul_assoc,← div_eq_mul_inv,div_lt_one (sub_pos.mpr h),norm_smul,norm_conj]
      linarith

omit [Nontrivial E] in
theorem jumpRatio_eval (hc : ‖c‖ < 1) (hd : ‖D‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (e : E →L[ℂ] ℂ) (he : ∀ v, e (D v) = w * e v) (ρ : ℝ) (v : E) :
    e (jumpRatio c ρ D v) = reflectedRatio c ρ w * e v := by
  have hi : (1 - conj c • D) * jumpInverse c D = 1 :=
    mul_neg_geom_series (conj c • D) (strict_aux hc hd)
  have heq := congrArg (fun T : E →L[ℂ] E => e (T v)) hi
  change e (jumpInverse c D v - conj c • D (jumpInverse c D v)) = e v at heq
  rw [map_sub,map_smul,smul_eq_mul,he] at heq
  change e ((ρ:ℂ) • D (jumpInverse c D v)) = _
  rw [map_smul,smul_eq_mul,he,reflectedRatio,← heq]
  rw [div_mul_eq_mul_div,eq_div_iff (ratio_den_ne hc hw)]
  ring

omit [CompleteSpace E] [Nontrivial E] in
theorem jump_pow_eval (e : E →L[ℂ] ℂ) (he : ∀ v, e (D v) = w * e v) (v : E) (n : ℕ) :
    e ((D ^ n) v) = w ^ n * e v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    change e (D ((D ^ n) v)) = _
    rw [he,ih]

end Goldberg.Surgery
