import Goldberg.DerivativeBounds.NodeEnvelope

/-! The half-turn reflection on the middle circle of the two-sheet model. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def halfTurn (D : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → D (σ * -conj z) = D (σ * z)

theorem fourier_half (k : ℤ) (x : 𝕋) :
    fourier k (x + (Real.pi : 𝕋)) = fourier k x * (-1:ℂ)^k := by
  rw [fourier_apply,smul_add,toCircle_add,Circle.coe_mul,
    ← fourier_apply,← fourier_apply,phase,exp_pi_mul_I]

variable {D : ℂ → ℂ} {σ J : ℝ}

theorem parity (hs : symmAt D σ) (hr : halfTurn D σ) (k : ℕ) :
    realMode D σ (-(k:ℤ)) = (-1:ℝ)^k * realMode D σ k := by
  have h (x : 𝕋) : circularTrace D σ (-x + (Real.pi : 𝕋)) = circularTrace D σ x := by
    rw [circularTrace,fourier_half,zpow_one,mul_neg_one,fourier_at_neg]
    exact hr _ (by rw [fourier_apply,Circle.norm_coe])
  apply Complex.ofReal_injective
  push_cast
  rw [realMode_eq hs,realMode_eq hs,fourierCoeff,fourierCoeff,neg_neg,
    ← integral_const_mul]
  conv_lhs =>
    rw [← integral_add_right_eq_self _ (Real.pi : 𝕋),← integral_neg_eq_self]
  simp only [smul_eq_mul,fourier_half,h,zpow_natCast,fourier_at_neg,fourier_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

theorem major_two (hj : 0 < J) (hσ : σ ∈ Ioo J 1) (hsq : σ^2=J)
    (ht : J < 0.7) (hD : HolAnn J D) (hs : symmAt D σ)
    (hi : circleMean D (J/0.7) ≤ 59) (hr : halfTurn D σ) :
    majorized (realMode D σ) σ 59 := by
  have hi' : J/0.7 ∈ Ioo J 1 :=
    ⟨by rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith,
     by rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith⟩
  have h := tail_left hj hσ hsq hi' hD hs hi
  rintro (i|i)
  · have hh := h i
    rw [parity hs hr,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
    exact hh
  · exact h (i+1)

end Goldberg.Node
