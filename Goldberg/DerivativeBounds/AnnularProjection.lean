import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive-majorant estimates for derivative projections. -/

open scoped BigOperators

namespace Goldberg.Annular

/-- The dimensionless derivative multiplier for the positive projection.
The natural exponent `k.toNat - 1` is used only for strictly positive `k`. -/
def projectionWeight (q : ℝ) (k : ℤ) : ℝ :=
  if 0 < k then (k.toNat : ℝ) * q ^ (k.toNat - 1) else 0

private theorem succ_mul_pow_le_one {q : ℝ} (hq : 0 ≤ q) (hq₂ : 2 * q ≤ 1) (n : ℕ) :
    (n + 1 : ℝ) * q ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      (n + 1 + 1 : ℝ) * (q ^ n * q) = ((n + 1 + 1 : ℝ) * q) * q ^ n := by ring
      _ ≤ (n + 1 : ℝ) * q ^ n := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hq₁ : q ≤ 1 := by linarith
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hq₁)]
      _ ≤ 1 := ih

theorem projectionWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (k : ℤ) :
    0 ≤ projectionWeight q k := by
  unfold projectionWeight
  split <;> positivity

theorem projectionWeight_le_one {q : ℝ} (hq : 0 ≤ q) (hq₂ : 2 * q ≤ 1) (k : ℤ) :
    projectionWeight q k ≤ 1 := by
  by_cases hk : 0 < k
  · have hn : 0 < k.toNat := by omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [projectionWeight, hk, hn'] using succ_mul_pow_le_one hq hq₂ n
  · simp [projectionWeight, hk]

/-- Deduct a finite collection of deficits from a total mass bound. -/
theorem finiteProjectionLoss {ι : Type*}
    {mass weight : ι → ℝ} {B : ℝ} (F : Finset ι)
    (hm : ∀ i, 0 ≤ mass i) (hs : Summable mass)
    (hw₀ : ∀ i, 0 ≤ weight i) (hw₁ : ∀ i, weight i ≤ 1)
    (hB : ∑' i, mass i ≤ B) :
    (∑' i, mass i * weight i) ≤ B - ∑ i ∈ F, mass i * (1 - weight i) := by
  have hw : Summable (fun i ↦ mass i * weight i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hm i) (hw₀ i))
      (fun i ↦ mul_le_of_le_one_right (hm i) (hw₁ i)) hs
  have hd : Summable (fun i ↦ mass i * (1 - weight i)) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hm i) (sub_nonneg.mpr (hw₁ i)))
      (fun i ↦ mul_le_of_le_one_right (hm i) (by linarith [hw₀ i])) hs
  have hdiff : (∑' i, mass i * (1 - weight i)) = (∑' i, mass i) - ∑' i, mass i * weight i := by
    rw [← hs.tsum_sub hw]
    congr 1
    funext i
    ring
  have hF := hd.sum_le_tsum F (fun i _ ↦ mul_nonneg (hm i) (sub_nonneg.mpr (hw₁ i)))
  linarith

/-- Absolute derivative contribution from one Laurent monomial of exponent `k`,
with the coefficient normalized on the circle of radius `t`. -/
noncomputable def projectedMonomialDeriv (t : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  if 0 < k then (k.toNat : ℂ) * (t : ℂ)⁻¹ * (z / (t : ℂ)) ^ (k.toNat - 1) else 0

theorem norm_projectedMonomialDeriv_le {t R : ℝ} {z : ℂ}
    (ht : 0 < t) (hR : ‖z‖ ≤ R) (k : ℤ) :
    ‖projectedMonomialDeriv t k z‖ ≤ projectionWeight (R / t) k / t := by
  by_cases hk : 0 < k
  · simp only [projectedMonomialDeriv, projectionWeight, hk, ite_true, norm_mul,
      Complex.norm_natCast, norm_inv, norm_pow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    rw [div_eq_mul_inv ((k.toNat : ℝ) * (R / t) ^ (k.toNat - 1)), mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ht.le)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hR ht.le) _)
      (Nat.cast_nonneg _)
  · simp [projectedMonomialDeriv, projectionWeight, hk]

/-- A finite-square bound for one signed covering mode and its two
coefficientwise majorants. The arrays `a` and `b` are already weighted
at the radius `t`. -/
theorem projectedConvolutionBound {t R amp E : ℝ} {k : ℤ} (D : ℕ) {z : ℂ}
    {u v : ℕ → ℂ} {a b : ℕ → ℝ} {c : ℂ}
    (ht : 0 < t) (hR : ‖z‖ ≤ R) (hRt : 2 * R ≤ t)
    (ha : ∀ i, ‖u i‖ ≤ a i) (hb : ∀ i, ‖v i‖ ≤ b i)
    (hs : Summable (fun i : ℕ × ℕ ↦ a i.1 * b i.2))
    (hamp : ‖c‖ ≤ amp) (hE : ∑' i : ℕ × ℕ, a i.1 * b i.2 ≤ E) :
    Summable (fun i : ℕ × ℕ ↦
      c * u i.1 * v i.2 * projectedMonomialDeriv t (k + (i.1 : ℤ) - i.2) z) ∧
    ‖∑' i : ℕ × ℕ, c * u i.1 * v i.2 *
      projectedMonomialDeriv t (k + (i.1 : ℤ) - i.2) z‖ ≤
      amp / t * (E - ∑ i ∈ (Finset.range (D + 1)).product (Finset.range (D + 1)),
        a i.1 * b i.2 * (1 - projectionWeight (R / t) (k + (i.1 : ℤ) - i.2))) := by
  let mass (i : ℕ × ℕ) : ℝ := a i.1 * b i.2
  let weight (i : ℕ × ℕ) : ℝ := projectionWeight (R / t) (k + (i.1 : ℤ) - i.2)
  let term (i : ℕ × ℕ) : ℂ :=
    c * u i.1 * v i.2 * projectedMonomialDeriv t (k + (i.1 : ℤ) - i.2) z
  have hmass (i : ℕ × ℕ) : 0 ≤ mass i :=
    mul_nonneg ((norm_nonneg _).trans (ha i.1)) ((norm_nonneg _).trans (hb i.2))
  have hq₀ : 0 ≤ R / t := div_nonneg ((norm_nonneg _).trans hR) ht.le
  have hq₁ : 2 * (R / t) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ ht, one_mul]
    exact hRt
  have hweight₀ (i : ℕ × ℕ) : 0 ≤ weight i := projectionWeight_nonneg hq₀ _
  have hweight₁ (i : ℕ × ℕ) : weight i ≤ 1 := projectionWeight_le_one hq₀ hq₁ _
  have hamp₀ : 0 ≤ amp := (norm_nonneg _).trans hamp
  have hsweighted : Summable (fun i ↦ mass i * weight i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hmass i) (hweight₀ i))
      (fun i ↦ mul_le_of_le_one_right (hmass i) (hweight₁ i)) hs
  have hterm (i : ℕ × ℕ) : ‖term i‖ ≤ amp / t * (mass i * weight i) := by
    simp only [term, norm_mul]
    calc
      ‖c‖ * ‖u i.1‖ * ‖v i.2‖ * ‖projectedMonomialDeriv t (k + (i.1 : ℤ) - i.2) z‖
          ≤ amp * a i.1 * b i.2 * (weight i / t) := by
        have hleft := mul_le_mul (mul_le_mul hamp (ha i.1) (norm_nonneg _) hamp₀)
          (hb i.2) (norm_nonneg _) (mul_nonneg hamp₀ ((norm_nonneg _).trans (ha i.1)))
        exact mul_le_mul hleft (norm_projectedMonomialDeriv_le ht hR _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hamp₀ ((norm_nonneg _).trans (ha i.1)))
            ((norm_nonneg _).trans (hb i.2)))
      _ = amp / t * (mass i * weight i) := by simp only [mass]; ring
  have hmajor := hsweighted.mul_left (amp / t)
  have hsumNorm : Summable (fun i ↦ ‖term i‖) :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hterm hmajor
  refine ⟨hsumNorm.of_norm, ?_⟩
  calc
    ‖∑' i, term i‖ ≤ ∑' i, ‖term i‖ := norm_tsum_le_tsum_norm hsumNorm
    _ ≤ ∑' i, amp / t * (mass i * weight i) := hsumNorm.tsum_le_tsum hterm hmajor
    _ = amp / t * ∑' i, mass i * weight i := hsweighted.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finiteProjectionLoss _ hmass hs hweight₀ hweight₁ hE) (div_nonneg hamp₀ ht.le)

end Goldberg.Annular
