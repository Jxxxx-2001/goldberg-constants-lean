import Goldberg.DerivativeBounds.AnnularMajorant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries
open scoped BigOperators

namespace Goldberg.Annular

private def geometricSeries (y : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun n ↦ y ^ n)

/-- The positive series with coefficient x y^n in degree n > 0 and zero
constant coefficient. -/
noncomputable def geometricLiftMajorant (x y : ℝ) : PowerSeries ℝ :=
  C (x * y) * (geometricSeries y * X)

theorem coeff_geometricLiftMajorant_succ (x y : ℝ) (n : ℕ) :
    coeff (n + 1) (geometricLiftMajorant x y) = x * y ^ (n + 1) := by
  rw [geometricLiftMajorant, coeff_C_mul, ← pow_one (X : PowerSeries ℝ),
    coeff_mul_X_pow, geometricSeries, coeff_mk, pow_succ]
  ring

@[simp] theorem constantCoeff_geometricLiftMajorant (x y : ℝ) :
    constantCoeff (geometricLiftMajorant x y) = 0 := by
  simp [geometricLiftMajorant]

private theorem coeff_geometricSeries_pow (y : ℝ) (k n : ℕ) :
    coeff n (geometricSeries y ^ (k + 1)) = y ^ n * ((n + k).choose k : ℝ) := by
  induction k generalizing n with
  | zero => simp [geometricSeries]
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ = ∑ i ∈ Finset.range (n + 1), y ^ n * (((i + k).choose k : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hidx : i + (n - i) = n := by omega
        rw [ih, geometricSeries, coeff_mk, mul_right_comm, ← pow_add, hidx]
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Nat.cast_sum, Nat.sum_range_add_choose, Nat.add_assoc]

private theorem coeff_geometricLiftMajorant_pow (x y : ℝ) {n k : ℕ} (hk : k ≤ n) :
    coeff (n + 1) (geometricLiftMajorant x y ^ (k + 1)) =
      x ^ (k + 1) * y ^ (n + 1) * (n.choose k : ℝ) := by
  rw [geometricLiftMajorant, mul_pow, mul_pow, ← map_pow, coeff_C_mul,
    coeff_mul_X_pow', ite_eq_left (by omega), coeff_geometricSeries_pow]
  have h : n + 1 - (k + 1) = n - k := by omega
  rw [h, Nat.sub_add_cancel hk, mul_pow]
  calc
    _ = x ^ (k + 1) * (y ^ (k + 1) * y ^ (n - k)) * (n.choose k : ℝ) := by ring
    _ = _ := by
      rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]

/-- Finite expression for a coefficient of the formal exponential
substitution, valid because the substituted series has zero constant term. -/
theorem coeff_formalExp {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : PowerSeries R} (hA : constantCoeff A = 0) (n : ℕ) :
    coeff n (PowerSeries.subst A (PowerSeries.exp R)) =
      ∑ k ∈ Finset.range (n + 1), (algebraMap ℚ R) (1 / (k.factorial : ℚ)) * coeff n (A ^ k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [PowerSeries.coeff_exp, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change (algebraMap ℚ R) (1 / (k.factorial : ℚ)) * coeff n (A ^ k) ≠ 0 at hk
  have hXdvd : (X : PowerSeries R) ∣ A := PowerSeries.X_dvd_iff.mpr hA
  have hn : ¬ n < k := fun hlt ↦
    hk (by rw [(PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hXdvd k)) n hlt, mul_zero])
  exact Finset.mem_range.mpr (by omega)

theorem coeff_formalExp_geometricLiftMajorant (x y : ℝ) (n : ℕ) :
    coeff n (PowerSeries.subst (geometricLiftMajorant x y) (PowerSeries.exp ℝ)) =
      geometricExpCoeff x y n := by
  cases n with
  | zero =>
    rw [coeff_formalExp (constantCoeff_geometricLiftMajorant x y)]
    simp [geometricExpCoeff]
  | succ n =>
    rw [coeff_formalExp (constantCoeff_geometricLiftMajorant x y), Finset.sum_range_succ',
      geometricExpCoeff]
    simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ite_false, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_geometricLiftMajorant_pow x y hk']
    rw [map_div₀, map_one, map_natCast]
    ring

private theorem norm_coeff_mul_le
    {A B : PowerSeries ℂ} {A' B' : PowerSeries ℝ}
    (hA : ∀ n, ‖coeff n A‖ ≤ coeff n A') (hB : ∀ n, ‖coeff n B‖ ≤ coeff n B')
    (n : ℕ) : ‖coeff n (A * B)‖ ≤ coeff n (A' * B') := by
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA p.1) (hB p.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hA p.1))

theorem norm_coeff_pow_le {A : PowerSeries ℂ} {B : PowerSeries ℝ}
    (hAB : ∀ n, ‖coeff n A‖ ≤ coeff n B) (k n : ℕ) :
    ‖coeff n (A ^ k)‖ ≤ coeff n (B ^ k) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le ih hAB n

theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R]
    {A : PowerSeries R} (hA : constantCoeff A = 0) {n k : ℕ} (h : n < k) :
    coeff n (A ^ k) = 0 := by
  have hXdvd : (X : PowerSeries R) ∣ A := PowerSeries.X_dvd_iff.mpr hA
  exact PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hXdvd k) n h

/-- Coefficientwise domination is preserved by exponentiation.
The zero constant coefficient makes each coefficient a finite sum. -/
theorem norm_coeff_formalExp_le {A : PowerSeries ℂ} {B : PowerSeries ℝ}
    (hA₀ : constantCoeff A = 0) (hB₀ : constantCoeff B = 0)
    (hAB : ∀ n, ‖coeff n A‖ ≤ coeff n B) (n : ℕ) :
    ‖coeff n (PowerSeries.subst A (PowerSeries.exp ℂ))‖ ≤
      coeff n (PowerSeries.subst B (PowerSeries.exp ℝ)) := by
  rw [coeff_formalExp hA₀, coeff_formalExp hB₀]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  have hnorm : ‖(algebraMap ℚ ℂ) (1 / (k.factorial : ℚ))‖ =
      (algebraMap ℚ ℝ) (1 / (k.factorial : ℚ)) := by
    simp only [map_div₀, map_one, map_natCast, norm_div, norm_one, Complex.norm_natCast]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (norm_coeff_pow_le hAB k n) (by
    rw [map_div₀, map_one, map_natCast]
    positivity)

end Goldberg.Annular
