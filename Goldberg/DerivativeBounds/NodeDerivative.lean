import Goldberg.DerivativeBounds.ModeSumData
import Goldberg.DerivativeBounds.NodeStatement
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Middle-circle normalization of the derivative modes of an analytic logarithm. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem phase (k : ℤ) (θ : ℝ) :
    fourier k (θ : 𝕋) = Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem trace_coe (F : ℂ → ℂ) (ρ θ : ℝ) :
    circularTrace F ρ (θ : 𝕋) = F (circleMap 0 ρ θ) := by
  rw [circularTrace, phase, circleMap_zero, zpow_one]

theorem trace_cont {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ w : ℂ, ‖w‖ = ρ → ContinuousAt F w) :
    Continuous (circularTrace F ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : ‖(ρ : ℂ) * fourier 1 x‖ = ρ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le,fourier_apply,Circle.norm_coe,mul_one]
  have hd : Continuous (fun y : 𝕋 ↦ (ρ : ℂ) * fourier 1 y) :=
    continuous_const.mul (map_continuous (fourier 1))
  exact (hF _ hx).comp (f := fun y : 𝕋 ↦ (ρ : ℂ) * fourier 1 y) hd.continuousAt

private theorem coeff_interval (F : ℂ → ℂ) (ρ : ℝ) (n : ℤ) :
    fourierCoeffOn (by positivity : 0 < 2*Real.pi)
      (fun θ => F (circleMap 0 ρ θ)) n = fourierCoeff (circularTrace F ρ) n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0,
    sub_zero,zero_add]
  simp_rw [trace_coe]

def euler (Φ : ℂ → ℂ) (w : ℂ) := w * deriv Φ w

theorem derivative_coefficient {Φ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ∀ w : ℂ, ‖w‖ = ρ → AnalyticAt ℂ Φ w) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (circularTrace (euler Φ) ρ) n =
      (n:ℂ) * fourierCoeff (circularTrace Φ ρ) n := by
  let P := circleMap 0 ρ
  have hp (x : ℝ) : ‖P x‖ = ρ :=
    mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hρ.le x)
  have hd (x : ℝ) : HasDerivAt (fun t => Φ (P t)) (I * euler Φ (P x)) x := by
    have h := (hΦ _ (hp x)).differentiableAt.hasDerivAt.scomp x
      (hasDerivAt_circleMap 0 ρ x)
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
  have hi := fourierCoeffOn_of_hasDerivAt (by positivity : 0 < 2*Real.pi) hn
    (fun t _ => hd t) (he.intervalIntegrable 0 _)
  have h0 : P (2*Real.pi) = P 0 := by simp [P,circleMap_zero, exp_two_pi_mul_I]
  rw [h0,sub_self,mul_zero,zero_sub,Complex.ofReal_zero,sub_zero,fourierCoeffOn.const_mul] at hi
  rw [← coeff_interval,← coeff_interval]
  dsimp only [P] at hi
  rw [hi]
  have hpi := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp [I_ne_zero]

end Goldberg.Node
