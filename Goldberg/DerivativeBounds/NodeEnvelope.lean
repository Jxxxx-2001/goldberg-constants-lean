import Goldberg.DerivativeBounds.NodeSpectrum
import Goldberg.DerivativeBounds.ModeSumModels

/-! Normalize at the middle circle and pass from the derivative bounds
to the logarithmic Laurent envelopes consumed by the rational certificates. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def circleMean (D : ℂ → ℂ) (ρ : ℝ) :=
  ∫ x, ‖circularTrace D ρ x‖ ∂haarAddCircle

def symmAt (D : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → D (σ * conj z) = conj (D (σ * z))

def majorized (c : ℤ → ℝ) (σ C : ℝ) : Prop :=
  ∀ k : ℤ, |c k| ≤ C * (σ/0.7)^k.natAbs

def Low (c : ℤ → ℝ) (σ a b d e : ℝ) : Prop :=
  |c 1| ≤ a * σ ∧ |c 2| ≤ b * (2*σ^2) ∧
  |c (-1)| ≤ d * σ ∧ |c (-2)| ≤ e * (2*σ^2)

variable {Φ D : ℂ → ℂ} {J σ C m : ℝ}

theorem central_change (hσ : 0 < σ) (hs : symmAt D σ) (k : ℤ) :
    |realMode D σ k| = ‖scaledCoeff D σ k‖ := by
  rw [scaledCoeff_eq_fourier D hσ, ← realMode_eq hs,Complex.norm_real,Real.norm_eq_abs]

theorem tail_left (hj : 0 < J) (hσ : σ ∈ Ioo J 1) (hsq : σ^2=J)
    (ht : J/0.7 ∈ Ioo J 1) (hD : HolAnn J D) (hs : symmAt D σ)
    (hme : circleMean D (J/0.7) ≤ C) (i : ℕ) :
    |realMode D σ (-(i:ℤ))| ≤ C*(σ/0.7)^i := by
  have hp := hj.trans hσ.1
  have hq := hj.trans ht.1
  rw [central_change hp hs,scaledCoeff_change hj hσ ht hD, norm_mul,
    norm_zpow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg hq.le,zpow_neg,zpow_natCast,← inv_pow]
  have h : (σ/(J/0.7))⁻¹ = σ/0.7 := by
    rw [← hsq]
    field_simp
  rw [h,mul_comm]
  exact mul_le_mul_of_nonneg_right ((scaledCoeff_bound D hq _).trans hme) (by positivity)

theorem tail_right (hj : 0 < J) (hσ : σ ∈ Ioo J 1)
    (ht : 0.7 ∈ Ioo J 1) (hD : HolAnn J D) (hs : symmAt D σ)
    (hme : circleMean D 0.7 ≤ C) (i : ℕ) :
    |realMode D σ i| ≤ C*(σ/0.7)^i := by
  have hp := hj.trans hσ.1
  have hq := hj.trans ht.1
  rw [central_change hp hs,scaledCoeff_change hj hσ ht hD,norm_mul,
    norm_zpow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg hq.le,zpow_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right ((scaledCoeff_bound D hq _).trans hme) (by positivity)

theorem from_means (hj : 0 < J) (hσ : σ ∈ Ioo J 1) (hsq : σ^2=J)
    (ht : J < 0.7) (hD : HolAnn J D) (hs : symmAt D σ)
    (hi : circleMean D (J/0.7) ≤ C) (ho : circleMean D 0.7 ≤ C) :
    majorized (realMode D σ) σ C := by
  have hi' : J/0.7 ∈ Ioo J 1 := ⟨by rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith,by rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith⟩
  rintro (i|i)
  · exact tail_right hj hσ ⟨ht,by norm_num⟩ hD hs ho i
  · exact tail_left hj hσ hsq hi' hD hs hi (i+1)

theorem phi_norm (hj : 0 < J) (hσ : 0 < σ) (hsq : σ^2=J)
    (hΦ : ∀ w : ℂ, ‖w‖ = σ → AnalyticAt ℂ Φ w)
    (hD : ∀ w : ℂ, ‖w‖ = σ → D w = m + euler Φ w)
    (hs : symmAt D σ) (j : ℕ) (hj' : 0 < j) (b : Bool) :
    (j:ℝ)*σ^j*‖phiCoeff Φ J b j‖ = |realMode D σ (signedIndex b j)| := by
  have he : Real.sqrt J = σ := by rw [← hsq,Real.sqrt_sq hσ.le]
  have hn : signedIndex b j ≠ 0 := by cases b <;> simp [signedIndex,hj'.ne']
  have hw := shift_coefficient hσ hΦ hD (signedIndex b j)
  rw [ite_eq_right hn,zero_add] at hw
  rw [← Real.norm_eq_abs, ← Complex.norm_real, realMode_eq hs,hw,norm_mul,phiCoeff,he,
    circularLaurentCoeff,norm_div,norm_mul,norm_zpow,Complex.norm_real,
    Real.norm_of_nonneg hσ.le]
  cases b
  · simp only [signedIndex,Bool.false_eq_true,↓reduceIte,neg_neg,zpow_natCast,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hj.le,Int.cast_neg,
      Int.cast_natCast,norm_neg,Complex.norm_natCast]
    rw [← hsq,← pow_mul,mul_comm (2:ℕ) j,pow_mul]
    field_simp
  · simp only [signedIndex,↓reduceIte,zpow_neg,zpow_natCast,norm_one,div_one,
      Int.cast_natCast,Complex.norm_natCast]
    field_simp

theorem envelope {a b d e : ℝ} (hj : 0 < J) (hσ : 0 < σ) (hsq : σ^2=J)
    (hΦ : ∀ w : ℂ, ‖w‖ = σ → AnalyticAt ℂ Φ w)
    (hD : ∀ w : ℂ, ‖w‖ = σ → D w = m + euler Φ w)
    (hs : symmAt D σ) (ht : majorized (realMode D σ) σ C)
    (hl : Low (realMode D σ) σ a b d e) : Envelope Φ J 0.7 C a b d e := by
  intro j hp
  have H := phi_norm hj hσ hsq hΦ hD hs j hp
  have hpos : 0 < (j:ℝ) * σ^j := by positivity
  constructor <;> apply (mul_le_mul_iff_right₀ hpos).mp
  all_goals rw [H]
  all_goals
    rcases hl with ⟨ha,hb,hd,he⟩
    by_cases hj1 : j = 1
    · subst j
      simp [signedIndex,amplitude]; nlinarith
    by_cases hj2 : j = 2
    · subst j
      norm_num [signedIndex,amplitude]; nlinarith
    have eq : (j:ℝ)*σ^j * (C/((j:ℝ)*0.7^j)) = C*(σ/0.7)^j := by
      rw [div_pow]
      field_simp
    simp only [amplitude,hj1,hj2,↓reduceIte,eq,signedIndex]
    first | simpa using ht (j:ℤ) | simpa using ht (-(j:ℤ))

end Goldberg.Node
