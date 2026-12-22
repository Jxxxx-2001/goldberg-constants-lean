import Goldberg.DerivativeBounds.NodeSignal
import Goldberg.DerivativeBounds.NodeThetaBounds
import Goldberg.DerivativeBounds.NodeJacobi
import Goldberg.DerivativeBounds.NodeGamma

/-! A pointwise majorant for the three modular derivatives, and its circle average. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

open scoped Real

def Controlled (p : ℕ) (D : ℂ → ℂ) : Prop :=
  ∀ x ∈ band (innerRadius (K p)), ‖D (exp x)‖ ≤
    ‖multiplier p x‖ * (7/5 * max (τ p x).im (1/(τ p x).im) / (τ p x).im)

variable {p : ℕ} {D E : ℂ → ℂ} {b : Bool}

theorem Signal.control (hp : 1 < p) (h : Signal p b D) : Controlled p D := by
  intro x hx
  have hy := τ_im hp hx
  rw [h _ hx]
  cases b <;> simp only [ProductAt,Bool.false_eq_true,↓reduceIte,norm_mul,norm_neg,norm_pow]
  · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mpr
      (by rw [mul_comm]; exact theta₃_bound hy)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mpr
      (by rw [mul_comm]; exact theta₄_bound hy)) (norm_nonneg _)

theorem control_add (hp : 1 < p) (h : Signal p true D) (g : Signal p false E) :
    Controlled p (fun w => D w + E w) := by
  intro x hx
  have hy := τ_im hp hx
  have ht : D (exp x) + E (exp x) = -multiplier p x * halfTheta (τ p x)^4 := by
    rw [h _ hx,g _ hx]
    simp only [ProductAt,Bool.false_eq_true,↓reduceIte,jacobi_identity hy]
    ring
  dsimp only
  rw [ht,norm_mul,norm_neg,norm_pow]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mpr
      (by rw [mul_comm]; exact theta₂_bound hy)) (norm_nonneg _)

theorem cosh_lower (x : ℝ) : x^2+2 ≤ 2*Real.cosh x := by
  have h : (x/2)^2 ≤ Real.sinh (x/2)^2 := by
    rw [← sq_abs (x/2), ← sq_abs (Real.sinh _)]
    have hu := Real.self_le_sinh_iff.mpr (abs_nonneg (x/2))
    have hq : Real.sinh |x/2| = |Real.sinh (x/2)| := by
      rcases le_total 0 (x/2) with h|h
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_nonpos h,Real.sinh_neg,abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
    rw [hq] at hu
    gcongr
  have h1 := Real.cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h1
  nlinarith [Real.cosh_sq_sub_sinh_sq (x/2)]

theorem inner_y_le {x a d : ℝ} (hs : 0 < Real.sin a) (hd : 0 < d) :
    d*Real.sin a / (Real.cosh x - Real.cos a) ≤ 2*d*Real.sin a/(Real.sin a^2+x^2) := by
  have h1 : 0 < Real.sin a^2+x^2 := by positivity
  have h2 : Real.sin a^2+x^2 ≤ 2*(Real.cosh x - Real.cos a) := by
    nlinarith [Real.sin_sq_add_cos_sq a,cosh_lower x,sq_nonneg (1-Real.cos a)]
  have h3 : 0 < Real.cosh x - Real.cos a := by linarith
  rw [div_le_div_iff₀ h3 h1]
  convert mul_le_mul_of_nonneg_left h2 (mul_pos hd hs).le using 1
  ring

theorem mean_integral (D : ℂ → ℂ) (r : ℝ) :
    circleMean D r = (1 / (2*π)) * ∫ t in -π..π, ‖D (circleMap 0 r t)‖ := by
  let F := fun z : 𝕋 => ‖circularTrace D r z‖
  have h := AddCircle.intervalIntegral_preimage (2*π) (-π) F
  rw [show -π+2*π=π by ring,volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at h
  have eq : (fun t : ℝ => F (t:𝕋)) = fun t : ℝ => ‖D (circleMap 0 r t)‖ := by
    funext t
    simp only [F,trace_coe]
  rw [← eq,h,← mul_assoc,one_div_mul_cancel (by positivity),one_mul]
  rfl

end Goldberg.Node
