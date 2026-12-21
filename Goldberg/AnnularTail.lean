import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldberg.Annular

/-- Geometric estimate for the tail of one sign of the covering series. -/
theorem projectedModeTailBound {C z t : ℝ} (N : ℕ) {d : ℕ → ℂ}
    (hC : 0 ≤ C) (hz₀ : 0 ≤ z) (hz₁ : z < 1) (ht : 0 < t)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ C * z ^ (N + 1 + n) / ((N + 1 + n : ℕ) * t)) :
    Summable d ∧ ‖∑' n, d n‖ ≤ C * z ^ (N + 1) / ((N + 1 : ℕ) * t * (1 - z)) := by
  let A : ℝ := C * z ^ (N + 1) / ((N + 1 : ℕ) * t)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hz : ‖z‖ < 1 := by simpa only [Real.norm_of_nonneg hz₀] using hz₁
  have hgeom := (hasSum_geometric_of_norm_lt_one hz).mul_left A
  have hbound (n : ℕ) : ‖d n‖ ≤ A * z ^ n := by
    apply (hd n).trans
    rw [pow_add, ← mul_assoc]
    calc
      C * z ^ (N + 1) * z ^ n / ((N + 1 + n : ℕ) * t) ≤
          C * z ^ (N + 1) * z ^ n / ((N + 1 : ℕ) * t) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ ht.le
        exact_mod_cast Nat.le_add_right (N + 1) n
      _ = A * z ^ n := by dsimp [A]; ring
  have hnorm : Summable (fun n ↦ ‖d n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom.summable
  refine ⟨hnorm.of_norm, ?_⟩
  calc
    ‖∑' n, d n‖ ≤ ∑' n, ‖d n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, A * z ^ n := hnorm.tsum_le_tsum hbound hgeom.summable
    _ = C * z ^ (N + 1) / ((N + 1 : ℕ) * t * (1 - z)) := by
      rw [hgeom.tsum_eq]
      dsimp [A]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Derivative bound for the positive part of the lift term `bL`. The
coefficient `c n` corresponds to Laurent exponent `n + 1`. -/
theorem linearLiftDerivativeBound {P R : ℝ} {z b : ℂ} {c : ℕ → ℂ}
    (hR : ‖z‖ ≤ R) (hR₁ : R < 1) (hP : ∀ n, ‖c n‖ ≤ P) :
    Summable (fun n : ℕ ↦ b * c n * (n + 1 : ℕ) * z ^ n) ∧
    ‖∑' n : ℕ, b * c n * (n + 1 : ℕ) * z ^ n‖ ≤ ‖b‖ * P / (1 - R) ^ 2 := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hR' : ‖R‖ < 1 := by simpa only [Real.norm_of_nonneg hR₀] using hR₁
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * R ^ n) (1 / (1 - R) ^ 2) := by
    simpa only [Nat.choose_one_right] using hasSum_choose_mul_geometric_of_norm_lt_one 1 hR'
  have hs := hgeom.mul_left (‖b‖ * P)
  have hbound (n : ℕ) : ‖b * c n * (n + 1 : ℕ) * z ^ n‖ ≤ ‖b‖ * P * (((n + 1 : ℕ) : ℝ) * R ^ n) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← mul_assoc]
    have hleft := mul_le_mul_of_nonneg_left (hP n) (norm_nonneg b)
    have hright := pow_le_pow_left₀ (norm_nonneg z) hR n
    exact mul_le_mul (mul_le_mul_of_nonneg_right hleft (Nat.cast_nonneg _)) hright
      (pow_nonneg (norm_nonneg z) _) (by positivity)
  have hnorm : Summable (fun n : ℕ ↦ ‖b * c n * (n + 1 : ℕ) * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hs.summable
  refine ⟨hnorm.of_norm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' n : ℕ, ‖b‖ * P * (((n + 1 : ℕ) : ℝ) * R ^ n) :=
      hnorm.tsum_le_tsum hbound hs.summable
    _ = _ := by rw [hs.tsum_eq]; ring

end Goldberg.Annular
