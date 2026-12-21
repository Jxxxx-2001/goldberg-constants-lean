import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace BelgianChocolate.AnnulusLengthArithmetic

/-- The first nonnegative term of the logarithm series. -/
private theorem log_ratio_lower {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  have h := Real.sum_range_le_log_div hx₀ hx₁ 1
  simp only [Finset.sum_range_one, Nat.mul_zero, Nat.zero_add, pow_one] at h; linarith

private theorem log_seventeen_lower : (283 / 100 : ℝ) < Real.log 17 := by
  have h := log_ratio_lower (x := 1 / 33) (by norm_num) (by norm_num)
  have hratio : (1 + 1 / 33) / (1 - 1 / 33) = (17 / 16 : ℝ) := by norm_num
  rw [hratio] at h
  have hsplit : Real.log 17 = 4 * Real.log 2 + Real.log (17 / 16) := by
    rw [show (17 : ℝ) = (2 : ℝ)^4 * (17 / 16) by norm_num, Real.log_mul (by positivity)
      (by norm_num), Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

private theorem arcosh_seventeen_lower : (349 / 100 : ℝ) < Real.arcosh 17 := by
  have h := log_ratio_lower (x := 1 / 65) (by norm_num) (by norm_num)
  have hratio : (1 + 1 / 65) / (1 - 1 / 65) = (33 / 32 : ℝ) := by norm_num
  rw [hratio] at h
  have hsplit : Real.log 33 = 5 * Real.log 2 + Real.log (33 / 32) := by
    rw [show (33 : ℝ) = (2 : ℝ)^5 * (33 / 32) by norm_num, Real.log_mul (by positivity)
      (by norm_num), Real.log_pow]
    norm_num
  have hsqrt : (16 : ℝ) < Real.sqrt ((17 : ℝ)^2 - 1) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hlog : Real.log 33 < Real.arcosh 17 := by
    unfold Real.arcosh
    apply Real.log_lt_log (by norm_num)
    linarith
  linarith [Real.log_two_gt_d9]

/-- The strict margin in the length estimate for the annulus of radius ratio 17. -/
theorem pi_sq_lt_log_mul_arcosh_seventeen : Real.pi ^ 2 < Real.log 17 * Real.arcosh 17 := by
  calc
    Real.pi ^ 2 < (3.1416 : ℝ)^2 := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by decide)
    _ < (283 / 100 : ℝ) * (349 / 100 : ℝ) := by norm_num
    _ < Real.log 17 * Real.arcosh 17 := mul_lt_mul_of_pos' log_seventeen_lower arcosh_seventeen_lower
        (by norm_num) (by linarith [log_seventeen_lower])

theorem pi_sq_lt_log_mul_arcosh_of_seventeen_le {R : ℝ} (hR : 17 ≤ R) :
    Real.pi ^ 2 < Real.log R * Real.arcosh R := by
  have hR' : 1 < R := by linarith
  exact pi_sq_lt_log_mul_arcosh_seventeen.trans_le (mul_le_mul (Real.log_le_log (by norm_num) hR)
      ((Real.arcosh_le_arcosh (by norm_num) (by linarith)).2 hR)
      (Real.arcosh_nonneg (by norm_num)) (Real.log_pos hR').le)

/-- A strict annulus-length margin turns a weak translation-length bound into a strict trace bound. -/
theorem abs_trace_lt_twice_of_length_bound {R trace : ℝ} (hR : 1 < R)
    (hmargin : Real.pi ^ 2 < Real.log R * Real.arcosh R)
    (hlen : 2 * Real.arcosh (|trace| / 2) ≤ 2 * Real.pi ^ 2 / Real.log R) :
    |trace| < 2 * R := by
  have hlog := Real.log_pos hR
  have hquot : Real.pi ^ 2 / Real.log R < Real.arcosh R :=
    (div_lt_iff₀ hlog).2 (by simpa only [mul_comm (Real.log R)] using hmargin)
  have hlen' : Real.arcosh (|trace| / 2) < Real.arcosh R := by
    linarith [show 2 * Real.pi ^ 2 / Real.log R = 2 * (Real.pi ^ 2 / Real.log R) by ring]
  by_contra! htrace
  have habs : 0 < |trace| / 2 := by linarith
  have hmono : Real.arcosh R ≤ Real.arcosh (|trace| / 2) :=
    (Real.arcosh_le_arcosh (by linarith) habs).2 (by linarith)
  exact (not_lt_of_ge hmono) hlen'

theorem abs_trace_lt_thirty_four {trace : ℝ}
    (hlen : 2 * Real.arcosh (|trace| / 2) ≤ 2 * Real.pi ^ 2 / Real.log 17) :
    |trace| < 34 := by
  have h := abs_trace_lt_twice_of_length_bound (R := 17) (by norm_num) pi_sq_lt_log_mul_arcosh_seventeen hlen
  norm_num at h; exact h

theorem abs_trace_lt_thirty_eight {trace : ℝ}
    (hlen : 2 * Real.arcosh (|trace| / 2) ≤ 2 * Real.pi ^ 2 / Real.log 19) :
    |trace| < 38 := by
  have h := abs_trace_lt_twice_of_length_bound (R := 19) (by norm_num)
    (pi_sq_lt_log_mul_arcosh_of_seventeen_le (by norm_num)) hlen
  norm_num at h; exact h

end BelgianChocolate.AnnulusLengthArithmetic

/-! The integer matrix calculation after the first annulus trace bound. -/

namespace BelgianChocolate.FirstAnnulus

open Matrix
open scoped MatrixGroups

def zeroGenerator : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

def oneGenerator : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by norm_num [Matrix.det_fin_two_of]⟩

def translate (k : ℤ) : SL(2, ℤ) := ⟨!![1, 2 * k; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem trace_zero_mul_conjugate_one (M : SL(2, ℤ)) :
    Matrix.trace (↑(zeroGenerator * M * oneGenerator * M⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) =
      2 - 4 * (M 1 1) ^ 2 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe M
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp [zeroGenerator, oneGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination 2 * hdet

theorem bottomRight_eq_neg_one_or_one_of_trace_bound {d : ℤ} (hodd : Odd d)
    (htrace : |2 - 4 * d ^ 2| < 34) : d = -1 ∨ d = 1 := by
  have hpos := (abs_lt.mp htrace).1
  have hsq : d ^ 2 < 9 := by linarith
  have hlo : -3 < d := by
    by_contra! hd
    nlinarith [mul_nonneg (show 0 ≤ -3 - d by omega) (show 0 ≤ 3 - d by omega)]
  have hhi : d < 3 := by
    by_contra! hd
    nlinarith [mul_nonneg (show 0 ≤ d - 3 by omega) (show 0 ≤ d + 3 by omega)]
  obtain ⟨k, hk⟩ := hodd
  omega

/-- An absolute first-annulus trace bound below 34 forces the lower-right
entry of the odd-diagonal conjugating matrix to have square one. -/
theorem bottomRight_sq_eq_one_of_trace_bound (M : SL(2, ℤ)) (hodd : Odd (M 1 1))
    (htrace : |Matrix.trace (↑(zeroGenerator * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ)| < 34) : (M 1 1) ^ 2 = 1 := by
  rw [trace_zero_mul_conjugate_one] at htrace
  rcases bottomRight_eq_neg_one_or_one_of_trace_bound hodd htrace with h | h <;> simp [h]

private theorem translate_commutes_zero (k : ℤ) : Commute (translate k) zeroGenerator := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [translate, zeroGenerator, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem commute_one_of_entries (N : SL(2, ℤ))
    (hupper : N 0 1 = 0) (hdiag : N 0 0 = N 1 1) : Commute N oneGenerator := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [oneGenerator, Matrix.mul_apply, Fin.sum_univ_two, hupper, hdiag, add_comm, mul_comm]

/-- With the stated parity conditions, the first trace bound permits a single
even translation which fixes the zero generator and conjugates the other
monodromy to the one generator. -/
theorem exists_normalization_of_trace_bound (M : SL(2, ℤ)) (hodd : Odd (M 1 1)) (heven : Even (M 0 1))
    (htrace : |Matrix.trace (↑(zeroGenerator * M * oneGenerator * M⁻¹) : Matrix (Fin 2) (Fin 2) ℤ)| < 34) :
    ∃ k : ℤ, translate k * zeroGenerator * (translate k)⁻¹ = zeroGenerator ∧
      translate k * (M * oneGenerator * M⁻¹) * (translate k)⁻¹ = oneGenerator := by
  have htrace' := htrace
  rw [trace_zero_mul_conjugate_one] at htrace'
  have hsign := bottomRight_eq_neg_one_or_one_of_trace_bound hodd htrace'
  obtain ⟨j, hj⟩ := heven
  let k : ℤ := -(j * M 1 1)
  let N : SL(2, ℤ) := translate k * M
  have hupper : N 0 1 = 0 := by
    change ((↑(translate k * M) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) = 0
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [translate, Matrix.mul_apply, Fin.sum_univ_two, k]
    rw [hj]
    rcases hsign with hd | hd <;> rw [hd] <;> ring
  have hbr : N 1 1 = M 1 1 := by
    change ((↑(translate k * M) : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = _
    rw [Matrix.SpecialLinearGroup.coe_mul]; simp [translate, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : N 0 0 = N 1 1 := by
    have hdet := Matrix.SpecialLinearGroup.det_coe N
    rw [Matrix.det_fin_two] at hdet
    change N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 at hdet
    rw [hupper, zero_mul, sub_zero, hbr] at hdet
    rw [hbr]
    rcases hsign with hd | hd <;> rw [hd] at hdet ⊢ <;> omega
  refine ⟨k, ?_, ?_⟩
  · rw [(translate_commutes_zero k).eq]
    simp [mul_assoc]
  · calc
      translate k * (M * oneGenerator * M⁻¹) * (translate k)⁻¹ =
          N * oneGenerator * N⁻¹ := by simp [N, mul_assoc]
      _ = oneGenerator * N * N⁻¹ := by rw [(commute_one_of_entries N hupper hdiag).eq]
      _ = oneGenerator := by simp [mul_assoc]

/-- Conditional final arithmetic step for the first concrete annulus.
The input is the length inequality for the trace of the identified product. -/
theorem exists_normalization_of_length_bound (M : SL(2, ℤ)) (hodd : Odd (M 1 1)) (heven : Even (M 0 1))
    (hlen : let trace : ℝ := (Matrix.trace (↑(zeroGenerator * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ) : ℤ)
      2 * Real.arcosh (|trace| / 2) ≤ 2 * Real.pi ^ 2 / Real.log 17) :
    ∃ k : ℤ, translate k * zeroGenerator * (translate k)⁻¹ = zeroGenerator ∧
      translate k * (M * oneGenerator * M⁻¹) * (translate k)⁻¹ = oneGenerator := by
  have htrace := BelgianChocolate.AnnulusLengthArithmetic.abs_trace_lt_thirty_four hlen
  apply exists_normalization_of_trace_bound M hodd heven
  exact_mod_cast htrace

end BelgianChocolate.FirstAnnulus

namespace BelgianChocolate.FirstAnnulus

open scoped MatrixGroups

/-- The zero-cusp matrix is the positive level-two translation. -/
theorem zeroGenerator_eq_T_sq : zeroGenerator = ModularGroup.T ^ (2 : ℕ) := by decide

/-- In the original upper-half-plane coordinate, the positive one-cusp
translation is conjugated by the matrix acting as negative inversion. -/
theorem oneGenerator_eq_S_T_sq_S_inv :
    oneGenerator = ModularGroup.S * ModularGroup.T ^ (2 : ℕ) * ModularGroup.S⁻¹ := by
  decide

theorem zeroGenerator_mem_gammaTwo : zeroGenerator ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

theorem oneGenerator_mem_gammaTwo : oneGenerator ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

end BelgianChocolate.FirstAnnulus

/-! Trace calculation and integer exclusion for the second annulus.
The word is read from left to right, starting at the prescribed basepoint. -/

namespace BelgianChocolate.SecondAnnulus

open Matrix BelgianChocolate.FirstAnnulus
open scoped MatrixGroups

/-- The first, reflected letter of the three-puncture peripheral word. -/
def reflectedGenerator (n : ℤ) : SL(2, ℤ) := translate n * oneGenerator * (translate n)⁻¹

/-- Lower puncture, zero, upper puncture, in path execution order. -/
def tripleMatrix (n : ℤ) : SL(2, ℤ) := reflectedGenerator n * zeroGenerator * oneGenerator

theorem reflectedGenerator_entries (n : ℤ) : ((reflectedGenerator n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - 4*n, 8*n^2; -2, 1 + 4*n] := by
  simp only [reflectedGenerator, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  change !![1, 2*n; 0, 1] * !![1, 0; -2, 1] * Matrix.adjugate !![1, 2*n; 0, 1] = _
  rw [Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem tripleMatrix_trace (n : ℤ) : Matrix.trace (↑(tripleMatrix n) : Matrix (Fin 2) (Fin 2) ℤ) =
      -(16*n*(n-1)+6) := by
  simp only [tripleMatrix, Matrix.SpecialLinearGroup.coe_mul, reflectedGenerator_entries, Matrix.trace_fin_two]
  change ((!![1 - 4*n, 8*n^2; -2, 1 + 4*n] * !![1, 2; 0, 1] * !![1, 0; -2, 1] :
    Matrix (Fin 2) (Fin 2) ℤ) 0 0) + _ = _
  simp [zeroGenerator, oneGenerator, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem one_of_odd_and_trace_lt_thirty_eight {n : ℤ} (hodd : Odd n)
    (htrace : |Matrix.trace (↑(tripleMatrix n) : Matrix (Fin 2) (Fin 2) ℤ)| < 38) :
    n = 1 := by
  rw [tripleMatrix_trace] at htrace
  have hsmall : n * (n - 1) < 2 := by linarith [(abs_lt.mp htrace).1]
  have hlo : 0 ≤ n := by
    by_contra! hn
    have h : 0 ≤ (-1-n)*(-n) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hhi : n < 2 := by
    by_contra! hn
    have h : 0 ≤ (n-2)*(n+1) := mul_nonneg (by omega) (by omega)
    nlinarith
  obtain ⟨k, hk⟩ := hodd
  omega

theorem one_of_odd_and_length_bound {n : ℤ} (hodd : Odd n)
    (hlen : let tr : ℝ := (Matrix.trace (↑(tripleMatrix n) : Matrix (Fin 2) (Fin 2) ℤ) : ℤ)
      2 * Real.arcosh (|tr| / 2) ≤ 2 * Real.pi ^ 2 / Real.log 19) :
    n = 1 := by
  apply one_of_odd_and_trace_lt_thirty_eight hodd
  have h := BelgianChocolate.AnnulusLengthArithmetic.abs_trace_lt_thirty_eight hlen
  exact_mod_cast h

theorem translate_mem_gammaTwo (n : ℤ) : translate n ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  change ((1 : ℤ) : ZMod 2) = 1 ∧ ((2*n : ℤ) : ZMod 2) = 0 ∧ ((0 : ℤ) : ZMod 2) = 0 ∧ ((1 : ℤ) : ZMod 2) = 1
  push_cast
  simp [show (2 : ZMod 2) = 0 by decide]

theorem reflectedGenerator_mem_gammaTwo (n : ℤ) : reflectedGenerator n ∈ CongruenceSubgroup.Gamma 2 :=
  (CongruenceSubgroup.Gamma 2).mul_mem
    ((CongruenceSubgroup.Gamma 2).mul_mem (translate_mem_gammaTwo n) oneGenerator_mem_gammaTwo)
    ((CongruenceSubgroup.Gamma 2).inv_mem (translate_mem_gammaTwo n))

end BelgianChocolate.SecondAnnulus
