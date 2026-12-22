import Goldberg.DerivativeBounds.NodeDerivative
import Goldberg.DerivativeBounds.ModeSumLaurent

/-! Exact Fourier identities for the Euler derivative on a circular annulus. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

variable {Φ D : ℂ → ℂ} {J σ m : ℝ}

theorem euler_mean (hσ : 0 < σ) (hΦ : ∀ w : ℂ, ‖w‖ = σ → AnalyticAt ℂ Φ w) :
    fourierCoeff (circularTrace (euler Φ) σ) 0 = 0 := by
  let P := circleMap 0 σ
  have hp (x : ℝ) : ‖P x‖ = σ :=
    mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hσ.le x)
  have hd (x : ℝ) : HasDerivAt (fun t => Φ (P t)) (I * euler Φ (P x)) x := by
    have h := (hΦ _ (hp x)).differentiableAt.hasDerivAt.scomp x
      (hasDerivAt_circleMap 0 σ x)
    convert h using 1
    · rfl
    · simp only [euler,P,smul_eq_mul]
      ring
  have he : Continuous (fun x => I * euler Φ (P x)) := by
    have hh : Continuous P := continuous_circleMap _ _
    apply continuous_const.mul
    apply hh.mul
    exact continuous_iff_continuousAt.mpr fun x =>
      (hΦ _ (hp x)).deriv.continuousAt.comp hh.continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (he.intervalIntegrable 0 (2*Real.pi))
  have h0 : P (2*Real.pi) = P 0 := by simp [P,circleMap_zero, exp_two_pi_mul_I]
  rw [h0,sub_self,intervalIntegral.integral_const_mul] at hi
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [neg_zero,fourier_zero,one_smul,trace_coe]
  rw [show (∫ t in (0:ℝ)..2*Real.pi, euler Φ (circleMap 0 σ t)) = 0 from
    (mul_eq_zero.mp hi).resolve_left I_ne_zero,smul_zero]

theorem shift_coefficient (hσ : 0 < σ) (hΦ : ∀ w : ℂ, ‖w‖ = σ → AnalyticAt ℂ Φ w)
    (hD : ∀ w : ℂ, ‖w‖ = σ → D w = m + euler Φ w) (n : ℤ) :
    fourierCoeff (circularTrace D σ) n =
      (if n = 0 then (m:ℂ) else 0) + n * fourierCoeff (circularTrace Φ σ) n := by
  have eq : circularTrace D σ = (fun _ : 𝕋 => (m:ℂ)) + circularTrace (euler Φ) σ := by
    ext1 x
    apply hD
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ.le,fourier_apply,Circle.norm_coe,mul_one]
  have hc := trace_cont (F := euler Φ) hσ (fun w hw =>
    continuousAt_id.mul (hΦ w hw).deriv.continuousAt)
  rw [eq, fourierCoeff.add (integrable_const _) (hc.integrable_of_hasCompactSupport
    (.of_compactSpace _)),Pi.add_apply, fourierCoeff_const]
  by_cases h : n = 0
  · subst n
    simp [euler_mean hσ hΦ]
  · simp [h,derivative_coefficient hσ hΦ h]

def realMode (D : ℂ → ℂ) (σ : ℝ) (n : ℤ) : ℝ :=
  (fourierCoeff (circularTrace D σ) n).re

theorem fourier_at_neg (n : ℤ) (x : 𝕋) :
    fourier n (-x) = conj (fourier n x) := by
  rw [fourier_apply,smul_neg,← neg_smul,← fourier_apply,fourier_neg]

theorem realMode_eq
    (hs : ∀ z : ℂ, ‖z‖ = 1 → D (σ * conj z) = conj (D (σ * z))) (n : ℤ) :
    (realMode D σ n : ℂ) = fourierCoeff (circularTrace D σ) n := by
  apply Complex.conj_eq_iff_re.mp
  have hs' (x : 𝕋) : circularTrace D σ (-x) = conj (circularTrace D σ x) := by
    rw [circularTrace,circularTrace,fourier_at_neg]
    exact hs _ (by rw [fourier_apply,Circle.norm_coe])
  rw [fourierCoeff, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [smul_eq_mul,map_mul,fourier_at_neg,hs']

theorem sample_eq (hj : 0 < J) (hσ : σ ∈ Ioo J 1)
    (hd : ∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → DifferentiableAt ℂ D w)
    (hs : ∀ z : ℂ, ‖z‖ = 1 → D (σ * conj z) = conj (D (σ * z)))
    {z : ℂ} (hz : ‖z‖ = 1) :
    sample (realMode D σ) z = D (σ * z) := by
  have hp := hj.trans hσ.1
  have hw : ‖(σ:ℂ)*z‖ ∈ Ioo J 1 := by
    rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,hz,mul_one]
  rw [sample,← (laurent_sum hj hσ hd hw).tsum_eq]
  apply tsum_congr
  intro k
  rw [realMode_eq hs,← scaledCoeff_eq_fourier _ hp,scaledCoeff,mul_zpow]
  ring

end Goldberg.Node
