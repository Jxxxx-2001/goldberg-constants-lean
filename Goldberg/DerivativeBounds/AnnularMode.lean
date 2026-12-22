import Goldberg.DerivativeBounds.AnnularFormalExp
import Goldberg.DerivativeBounds.AnnularDerivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Finite projection loss for a pair of exponential power series.
The two inputs model positive and negative Laurent powers at a fixed radius.
All summability and coefficient majorization is derived from geometric bounds. -/
noncomputable section
namespace Goldberg.Annular
open PowerSeries

def exponentialCoeffs (A : PowerSeries ℂ) (i : ℕ) : ℂ :=
  coeff i (PowerSeries.subst A (PowerSeries.exp ℂ))

def projectedMode (t : ℝ) (k : ℤ) (c : ℂ) (A B : PowerSeries ℂ) (z : ℂ) : ℂ :=
  ∑' i : ℕ × ℕ, c * exponentialCoeffs A i.1 * exponentialCoeffs B i.2 *
    projectedMonomial t (k + (i.1 : ℤ) - i.2) z

theorem exponentialCoeffs_le {x y : ℝ} {A : PowerSeries ℂ}
    (hA : constantCoeff A = 0) (h : ∀ i : ℕ, ‖coeff (i+1) A‖ ≤ x * y ^ (i+1)) (i : ℕ) :
    ‖exponentialCoeffs A i‖ ≤ geometricExpCoeff x y i := by
  rw [← coeff_formalExp_geometricLiftMajorant]
  apply norm_coeff_formalExp_le hA (constantCoeff_geometricLiftMajorant x y)
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hA]
  | succ n => rw [coeff_geometricLiftMajorant_succ]; exact h n

/-- Derivative of a signed projected mode, with the loss over a finite square.
The amplitude and total mass bounds are the only scalar majorants required. -/
theorem projectedMode_derivative_le
    {A B : PowerSeries ℂ} {t R x y u v E amp : ℝ} {k : ℤ} {z c : ℂ}
    (D : ℕ) (ht : 0 < t) (hz : ‖z‖ ≤ R) (hRt : 2 * R < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v < 1)
    (hA₀ : constantCoeff A = 0) (hB₀ : constantCoeff B = 0)
    (hA : ∀ i : ℕ, ‖coeff (i+1) A‖ ≤ x * y ^ (i+1))
    (hB : ∀ i : ℕ, ‖coeff (i+1) B‖ ≤ u * v ^ (i+1))
    (hc : ‖c‖ ≤ amp) (hE : Real.exp (x*y/(1-y) + u*v/(1-v)) ≤ E) :
    DifferentiableAt ℂ (projectedMode t k c A B) z ∧
    ‖deriv (projectedMode t k c A B) z‖ ≤
      amp / t * (E - ∑ i ∈ (Finset.range (D+1)).product (Finset.range (D+1)),
        geometricExpCoeff x y i.1 * geometricExpCoeff u v i.2 *
          (1 - projectionWeight (R/t) (k + (i.1 : ℤ) - i.2))) := by
  let a := geometricExpCoeff x y
  let b := geometricExpCoeff u v
  have ha := exponentialCoeffs_le hA₀ hA
  have hb := exponentialCoeffs_le hB₀ hB
  have sa := hasSum_geometricExpCoeff hx hy hy'
  have sb := hasSum_geometricExpCoeff hu hv hv'
  have hna : Summable (fun n ↦ ‖a n‖) := by
    simpa only [a, Real.norm_of_nonneg (geometricExpCoeff_nonneg hx hy _)] using sa.summable
  have hnb : Summable (fun n ↦ ‖b n‖) := by
    simpa only [b, Real.norm_of_nonneg (geometricExpCoeff_nonneg hu hv _)] using sb.summable
  have hs : Summable (fun i : ℕ × ℕ ↦ a i.1 * b i.2) :=
    summable_mul_of_summable_norm hna hnb
  have hsum : ∑' i : ℕ × ℕ, a i.1 * b i.2 ≤ E := by
    rw [← sa.summable.tsum_mul_tsum sb.summable hs, sa.tsum_eq, sb.tsum_eq, ← Real.exp_add]
    exact hE
  have hcoeff : Summable (fun i : ℕ × ℕ ↦
      ‖c * exponentialCoeffs A i.1 * exponentialCoeffs B i.2‖) := by
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) ?_ (hs.mul_left ‖c‖)
    intro i
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (ha _) (hb _) (norm_nonneg _) (geometricExpCoeff_nonneg hx hy _))
      (norm_nonneg _)
  have hd := hasDerivAt_projectedSeries (fun i : ℕ × ℕ ↦ k + (i.1 : ℤ) - i.2)
    (fun i ↦ c * exponentialCoeffs A i.1 * exponentialCoeffs B i.2)
    hcoeff ht (show ‖z‖ < t / 2 by linarith)
  refine ⟨hd.differentiableAt, ?_⟩
  unfold projectedMode
  rw [hd.deriv]
  exact (projectedConvolutionBound (k := k) D ht hz hRt.le ha hb hs hc hsum).2

end Goldberg.Annular
