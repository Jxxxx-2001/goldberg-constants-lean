import Goldberg.Monodromy.TwoPointDeck
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set Function UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg.TwoPoint

open BelgianChocolate.FirstAnnulus BelgianChocolate.SecondAnnulus
open Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups

/-- The matrix used here has a squared positive zero peripheral. -/
theorem trace_double_zero (M : SL(2, ℤ)) :
    Matrix.trace (↑(zeroGenerator ^ 2 * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ) = 2 - 8 * (M 1 1) ^ 2 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe M
  rw [Matrix.det_fin_two] at hdet
  simp only [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp [zeroGenerator, oneGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination 2 * hdet

/-- Translate the doubled trace estimate to the original normalization theorem
for the two unsquared peripheral generators. -/
theorem normalize_double_zero (M : SL(2, ℤ)) (hm : M ∈ CongruenceSubgroup.Gamma 2)
    (ht : |Matrix.trace (↑(zeroGenerator ^ 2 * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ)| ≤ 14) :
    ∃ k : ℤ, translate k * zeroGenerator ^ 2 * (translate k)⁻¹ = zeroGenerator ^ 2 ∧
      translate k * (M * oneGenerator * M⁻¹) * (translate k)⁻¹ = oneGenerator := by
  obtain ⟨_,hb,_,hd⟩ := CongruenceSubgroup.Gamma_mem.mp hm
  have hb' : 2 ∣ M 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb
  have hd' : 2 ∣ M 1 1 - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
    push_cast; rw [hd,sub_self])
  obtain ⟨b,hb''⟩ := hb'
  obtain ⟨d,hd''⟩ := hd'
  have hsmall : |Matrix.trace (↑(zeroGenerator * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ)| < 34 := by
    rw [trace_zero_mul_conjugate_one]
    rw [trace_double_zero] at ht
    obtain ⟨hlo,hhi⟩ := abs_le.mp ht
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨k,hk,hk'⟩ := exists_normalization_of_trace_bound M ⟨d, by omega⟩ ⟨b,by omega⟩ hsmall
  refine ⟨k, ?_, hk'⟩
  calc
    _ = (translate k * zeroGenerator * (translate k)⁻¹)^2 := by
      simp only [pow_two, mul_assoc, inv_mul_cancel_left]
    _ = zeroGenerator ^ 2 := by rw [hk]

/-- No common conjugating element is assumed. The upper bound for the trace
forces its existence and the projected lifts provide the actual sheet. -/
theorem inclusion_of_trace {U : Set ℂ} {μ : ℝ} {h : ℂ → ℂ}
    (F : C(U, Omega)) (hc : Canonical μ h)
    (a₀ : U) (e : lambdaPunctured ⁻¹' {F a₀})
    (u v : FundamentalGroup Omega (F a₀))
    (hgen : (FundamentalGroup.map F a₀).range ≤ Subgroup.closure {u,v})
    (M : SL(2, ℤ)) (hm : M ∈ CongruenceSubgroup.Gamma 2)
    (hu : liftLabel e u = zeroCuspDeck ^ 2)
    (hv : (liftLabel e v).val = sl2zToPSL2R (M * oneGenerator * M⁻¹))
    (ht : |Matrix.trace (↑(zeroGenerator ^ 2 * M * oneGenerator * M⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ)| ≤ 14) :
    pointedRangeInclusion F (candidateMap hc) := by
  obtain ⟨k,hk,hk'⟩ := normalize_double_zero M hm ht
  let d : Deck := ⟨sl2zToPSL2R (translate k), translate k, translate_mem_gammaTwo k, rfl⟩
  apply inclusion_of_generators F hc a₀ e u v d hgen
  · rw [hu]
    apply Subtype.ext
    change sl2zToPSL2R (translate k) * sl2zToPSL2R zeroGenerator ^ 2 *
      (sl2zToPSL2R (translate k))⁻¹ = sl2zToPSL2R zeroGenerator ^ 2
    simpa only [map_mul,map_inv,map_pow] using congrArg sl2zToPSL2R hk
  · apply Subtype.ext
    change sl2zToPSL2R (translate k) * (liftLabel e v).val *
      (sl2zToPSL2R (translate k))⁻¹ = sl2zToPSL2R oneGenerator
    rw [hv]
    simpa only [map_mul,map_inv] using congrArg sl2zToPSL2R hk'

end Goldberg.TwoPoint
