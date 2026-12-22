import Goldberg.DerivativeBounds.Annular
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Circular Fourier inequalities for the annular lift. -/

open AddCircle Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Goldberg.Annular

variable {T : ℝ} [Fact (0 < T)]

/-- A nonnegative real circular profile has every Fourier coefficient bounded
by its mean. -/
theorem norm_fourierCoeff_le_mean {f : AddCircle T → ℝ} (hn : ∀ x, 0 ≤ f x) (j : ℤ) :
    ‖fourierCoeff (fun x ↦ (f x : ℂ)) j‖ ≤ ∫ x, f x ∂haarAddCircle := by
  rw [fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext x
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (hn x)]

private theorem fourierCoeff_conjugate (f : AddCircle T → ℂ) (j : ℤ) :
    fourierCoeff (fun x ↦ conj (f x)) j = conj (fourierCoeff f (-j)) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  simp only [neg_neg, smul_eq_mul, map_mul, fourier_neg]

private theorem fourierCoeff_twoRe {f : AddCircle T → ℂ} (hf : Continuous f) (j : ℤ) :
    fourierCoeff (fun x ↦ ((2 * (f x).re : ℝ) : ℂ)) j =
      fourierCoeff f j + conj (fourierCoeff f (-j)) := by
  simp_rw [← Complex.add_conj]
  have hi : Integrable f haarAddCircle := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Continuous (fun x ↦ conj (f x)) := Complex.continuous_conj.comp hf
  have hic : Integrable (fun x ↦ conj (f x)) haarAddCircle :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change fourierCoeff (f + (fun x ↦ conj (f x))) j = _
  rw [fourierCoeff.add hi hic, Pi.add_apply, fourierCoeff_conjugate]

private theorem fourierCoeff_const_sub {f : AddCircle T → ℂ}
    (hf : Continuous f) (c : ℂ) (j : ℤ) (hj : j ≠ 0) :
    fourierCoeff (fun x ↦ c - f x) j = -fourierCoeff f j := by
  have hn : Integrable (fun x ↦ -f x) haarAddCircle :=
    hf.neg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hneg : fourierCoeff (fun x ↦ -f x) j = -fourierCoeff f j := by
    simpa using fourierCoeff.const_mul f (-1) j
  simp_rw [sub_eq_add_neg]
  change fourierCoeff ((fun _ : AddCircle T ↦ c) + (fun x ↦ -f x)) j = _
  rw [fourierCoeff.add (integrable_const c) hn, Pi.add_apply, hneg, fourierCoeff_const]
  simp [hj]

set_option maxHeartbeats 1200000 in
private theorem fourierCoeff_sub_const {f : AddCircle T → ℂ}
    (hf : Continuous f) (c : ℂ) (j : ℤ) (hj : j ≠ 0) :
    fourierCoeff (fun x ↦ f x - c) j = fourierCoeff f j := by
  have hi : Integrable f haarAddCircle := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (fun x ↦ f x - c) = (f + (fun _ ↦ -c)) := by
    funext x
    rw [Pi.add_apply, sub_eq_add_neg]
  rw [heq]
  rw [fourierCoeff.add hi (integrable_const (-c)), Pi.add_apply, fourierCoeff_const]
  simp [hj]

private theorem re_fourierCoeff_zero {f : AddCircle T → ℂ} (hf : Continuous f) :
    ∫ x, (f x).re ∂haarAddCircle = (fourierCoeff f 0).re := by
  have hi : Integrable f haarAddCircle := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa [fourierCoeff] using integral_re hi

/-- Bounds on the real part of the trace control the real mean and every
nonzero Fourier coefficient of twice the real part. -/
theorem fourierBoundaryBounds {f : AddCircle T → ℂ} {a b : ℝ}
    (hf : Continuous f) (ha : ∀ x, a ≤ (f x).re) (hb : ∀ x, (f x).re ≤ b)
    {j : ℤ} (hj : j ≠ 0) :
    (a ≤ (fourierCoeff f 0).re ∧ (fourierCoeff f 0).re ≤ b) ∧
    ‖fourierCoeff f j + conj (fourierCoeff f (-j))‖ ≤ 2 * (b - (fourierCoeff f 0).re) ∧
    ‖fourierCoeff f j + conj (fourierCoeff f (-j))‖ ≤ 2 * ((fourierCoeff f 0).re - a) := by
  let g (x : AddCircle T) := (f x).re
  have hg : Continuous g := Complex.continuous_re.comp hf
  have hgi : Integrable g haarAddCircle := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmean : ∫ x, g x ∂haarAddCircle = (fourierCoeff f 0).re := re_fourierCoeff_zero hf
  have hupper : ∫ x, 2 * (b - g x) ∂haarAddCircle = 2 * (b - (fourierCoeff f 0).re) := by
    rw [integral_const_mul, integral_sub (integrable_const _) hgi, hmean]
    simp
  have hlower : ∫ x, 2 * (g x - a) ∂haarAddCircle = 2 * ((fourierCoeff f 0).re - a) := by
    rw [integral_const_mul, integral_sub hgi (integrable_const _), hmean]
    simp
  have hre : Continuous (fun x ↦ ((2 * g x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hg)
  have habove := norm_fourierCoeff_le_mean
    (f := fun x ↦ 2 * (b - g x)) (fun x ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (hb x))) j
  have hbelow := norm_fourierCoeff_le_mean
    (f := fun x ↦ 2 * (g x - a)) (fun x ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (ha x))) j
  have hsubU (x : AddCircle T) :
      ((2 * (b - g x) : ℝ) : ℂ) = ((2 * b : ℝ) : ℂ) - ((2 * g x : ℝ) : ℂ) := by
    push_cast
    ring
  have hsubL (x : AddCircle T) :
      ((2 * (g x - a) : ℝ) : ℂ) = ((2 * g x : ℝ) : ℂ) - ((2 * a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hupper] at habove
  rw [hlower] at hbelow
  simp_rw [hsubU] at habove
  simp_rw [hsubL] at hbelow
  rw [fourierCoeff_const_sub hre _ _ hj, norm_neg, fourierCoeff_twoRe hf] at habove
  rw [fourierCoeff_sub_const hre _ _ hj, fourierCoeff_twoRe hf] at hbelow
  refine ⟨⟨?_, ?_⟩, habove, hbelow⟩
  · rw [← hmean]
    simpa using integral_mono (integrable_const a) hgi ha
  · rw [← hmean]
    simpa using integral_mono hgi (integrable_const b) hb

private noncomputable def frequencyCombination (L : ℤ → ℂ) (j : ℕ) (ρ : ℝ) : ℂ :=
  ((ρ ^ j : ℝ) : ℂ) * L j + ((ρ ^ j : ℝ) : ℂ)⁻¹ * conj (L (-(j : ℤ)))

private theorem continuousAt_frequencyCombination (L : ℤ → ℂ) (j : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContinuousAt (frequencyCombination L j) ρ := by
  have hp : ContinuousAt (fun x : ℝ ↦ ((x ^ j : ℝ) : ℂ)) ρ :=
    (Complex.continuous_ofReal.comp (continuous_id.pow j)).continuousAt
  exact (hp.mul continuousAt_const).add
    ((hp.inv₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero j hρ))).mul continuousAt_const)

/-- Circular trace inequalities at all interior radii imply the two limiting
boundary inequalities. The trace need only be continuous on each circle. -/
theorem annularBoundaryBounds
    {r J : ℝ} {L : ℤ → ℂ} {f : ℝ → AddCircle T → ℂ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hJ : 0 < J)
    (hf : ∀ ρ ∈ Ioo r 1, Continuous (f ρ))
    (hreal : ∀ ρ ∈ Ioo r 1, ∀ x,
      Real.log J - Real.log ρ ≤ (f ρ x).re ∧ (f ρ x).re ≤ -Real.log ρ)
    (hcoeff : ∀ ρ ∈ Ioo r 1, ∀ k : ℤ,
      fourierCoeff (f ρ) k = (ρ : ℂ) ^ k * L k)
    {j : ℕ} (hj : 0 < j) :
    let B := Real.log (r / J)
    let ξ := -(L 0).re
    0 ≤ ξ ∧ ξ ≤ B ∧
    ‖L j + conj (L (-(j : ℤ)))‖ ≤ 2 * ξ ∧
    ‖((r ^ j : ℝ) : ℂ) * L j + ((r ^ j : ℝ) : ℂ)⁻¹ * conj (L (-(j : ℤ)))‖
      ≤ 2 * (B - ξ) := by
  dsimp only
  have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  have hρ (ρ : ℝ) (hr : ρ ∈ Ioo r 1) :
      (Real.log J - Real.log ρ ≤ (L 0).re ∧ (L 0).re ≤ -Real.log ρ) ∧
      ‖frequencyCombination L j ρ‖ ≤ 2 * (-Real.log ρ - (L 0).re) ∧
      ‖frequencyCombination L j ρ‖ ≤ 2 * ((L 0).re - (Real.log J - Real.log ρ)) := by
    have h := fourierBoundaryBounds (hf ρ hr) (fun x ↦ (hreal ρ hr x).1)
      (fun x ↦ (hreal ρ hr x).2) hj'
    simpa [hcoeff ρ hr, frequencyCombination, zpow_neg, zpow_natCast] using h
  have : (𝓝[Ioo r (1 : ℝ)] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot hr₁
  have : (𝓝[Ioo r (1 : ℝ)] r).NeBot := left_nhdsWithin_Ioo_neBot hr₁
  have houterLog : Tendsto Real.log (𝓝[Ioo r (1 : ℝ)] (1 : ℝ)) (𝓝 (Real.log 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Real.continuousAt_log one_ne_zero)
  have hinnerLog : Tendsto Real.log (𝓝[Ioo r (1 : ℝ)] r) (𝓝 (Real.log r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Real.continuousAt_log hr₀.ne')
  have hmeanOuter : (L 0).re ≤ -Real.log 1 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds houterLog.neg (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ'
      exact (hρ ρ hρ').1.2)
  have hmeanInner : Real.log J - Real.log r ≤ (L 0).re :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hinnerLog) tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ'
      exact (hρ ρ hρ').1.1)
  have houter :
      ‖frequencyCombination L j 1‖ ≤ 2 * (-Real.log 1 - (L 0).re) :=
    le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_frequencyCombination L j one_ne_zero)).norm
      (tendsto_const_nhds.mul (houterLog.neg.sub tendsto_const_nhds)) (by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ'
        exact (hρ ρ hρ').2.1)
  have hinner :
      ‖frequencyCombination L j r‖ ≤ 2 * ((L 0).re - (Real.log J - Real.log r)) :=
    le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_frequencyCombination L j hr₀.ne')).norm
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.sub hinnerLog))) (by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ'
        exact (hρ ρ hρ').2.2)
  rw [Real.log_div hr₀.ne' hJ.ne']
  refine ⟨by simpa using hmeanOuter, by linarith, ?_, ?_⟩
  · simpa [frequencyCombination] using houter
  · dsimp [frequencyCombination] at hinner
    linarith

end Goldberg.Annular
