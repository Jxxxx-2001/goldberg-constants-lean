import Goldberg.NodeSeries
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic.NormNum

/-! The first three nonconstant terms of the Jacobi theta function, with
a uniform complex error estimate throughout the required nome disk. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

def approxTheta (q : ℂ) := 1 + 2 * (q + q^4 + q^9)

theorem theta_q_series {τ q : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q) :
    HasSum (fun n : ℕ => q ^ ((n+1)^2)) ((jacobiTheta τ - 1) / 2) := by
  refine (hasSum_nat_jacobiTheta hτ).congr_fun ?_
  intro n
  rw [← he, ← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem theta_approx {τ q : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q‖ ≤ 0.3) : ‖jacobiTheta τ - approxTheta q‖ ≤ 0.000000009 := by
  have hs := theta_q_series hτ he
  have h := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  have htail : ‖∑' j : ℕ, q^((j + 3 + 1)^2)‖ ≤ (1:ℝ)*0.3^16/(1-0.3^8) := by
    apply geom_tail (by norm_num) (by norm_num) 1 8 16 (by decide)
    intro j
    rw [norm_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have hh : jacobiTheta τ - approxTheta q = 2 * ∑' j : ℕ, q^((j+3+1)^2) := by
    unfold approxTheta
    linear_combination -2 * h
  rw [hh,norm_mul,Complex.norm_two]
  linarith

theorem theta_I_im : (jacobiTheta I).im = 0 := by
  have hs := theta_q_series (τ := I) (q := Real.exp (-π)) (by simp) (by
    rw [mul_assoc,I_mul_I,mul_neg_one,Complex.ofReal_exp,Complex.ofReal_neg])
  have h : (jacobiTheta I - 1) / 2 =
      ((∑' n : ℕ, Real.exp (-π) ^ ((n+1)^2) : ℝ) : ℂ) := by
    rw [← hs.tsum_eq,Complex.ofReal_tsum]
    simp
  have hi := congrArg Complex.im h
  norm_num [Complex.div_im] at hi
  linarith

theorem approxTheta_norm {q : ℂ} (hq : ‖q‖ ≤ 0.3) : ‖approxTheta q‖ ≤ 1.617 := by
  refine (norm_add_le 1 _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_two]
  have h := (norm_add_le (q+q^4) (q^9)).trans
    (add_le_add (norm_add_le q (q^4)) le_rfl)
  rw [norm_pow,norm_pow] at h
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hq 4
  have h9 := pow_le_pow_left₀ (norm_nonneg _) hq 9
  linarith

theorem fourth_error {z u : ℂ} {M ε : ℝ} (h : ‖z-u‖ ≤ ε)
    (hz : ‖z‖ ≤ M) (hu : ‖u‖ ≤ M) :
    ‖z^4-u^4‖ ≤ ε*(M+M)*(M^2+M^2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  rw [show z^4 - u^4 = (z-u)*(z+u)*(z^2+u^2) by ring, norm_mul, norm_mul]
  have h₂ := norm_add_le (z^2) (u^2)
  rw [norm_pow,norm_pow] at h₂
  have h₁ := norm_add_le z u
  gcongr
  · exact h₁.trans (add_le_add hz hu)
  · exact h₂.trans (by gcongr)

theorem theta_fourth_approx {τ q : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q‖ ≤ 0.3) : ‖jacobiTheta τ ^ 4 - approxTheta q ^ 4‖ ≤ 0.00000016 := by
  have h := theta_approx hτ he hq
  have h₁ := approxTheta_norm hq
  have h₂ : ‖jacobiTheta τ‖ ≤ 1.62 := by
    linarith [norm_sub_norm_le (jacobiTheta τ) (approxTheta q)]
  exact (fourth_error h h₂ (by linarith)).trans (by norm_num)

theorem exp_add_one {τ q : ℂ} (he : exp (π * I * τ) = q) :
    exp (π * I * (τ + 1)) = -q := by
  rw [mul_add,mul_one,Complex.exp_add,he,Complex.exp_pi_mul_I,mul_neg_one]

theorem theta_add_one_approx {τ q : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q‖ ≤ 0.3) : ‖jacobiTheta (τ+1) - approxTheta (-q)‖ ≤ 0.000000009 :=
  theta_approx (by simpa using hτ) (exp_add_one he) (by simpa using hq)

theorem theta_add_one_fourth_approx {τ q : ℂ} (hτ : 0 < τ.im) (he : exp (π * I * τ) = q)
    (hq : ‖q‖ ≤ 0.3) : ‖jacobiTheta (τ+1) ^ 4 - approxTheta (-q) ^ 4‖ ≤ 0.00000016 :=
  theta_fourth_approx (by simpa using hτ) (exp_add_one he) (by simpa using hq)

end Goldberg.Node
