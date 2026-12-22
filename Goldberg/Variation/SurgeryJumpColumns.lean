import Goldberg.Variation.SurgeryJumpNeumann

/-! The vector attached to mode -(n+1) by reflected extension. -/
noncomputable section
namespace Goldberg.Surgery
open Complex
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [CompleteSpace E]
    {D : E →L[ℂ] E} {u : E} {c w : ℂ} {ρ : ℝ}

def reflectionColumn (c : ℂ) (ρ : ℝ) (D : E →L[ℂ] E) (u : E) (n : ℕ) : E :=
  (D ^ 2) (((jumpRatio c ρ D)^(n+1)) u)

omit [CompleteSpace E] in
private theorem action_le {V : E →L[ℂ] E} (hv : ‖V‖ ≤ 1) (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖(V^n) u‖ ≤ 1 := by
  have hv' := (norm_pow_le V n).trans (pow_le_one₀ (norm_nonneg _) hv)
  exact ((V^n).le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hv')

omit [CompleteSpace E] in
theorem reflectionColumn_le (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (hd : ‖D‖ ≤ 1) (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖reflectionColumn c ρ D u n‖ ≤ 1 :=
  action_le hd (action_le (jumpRatio_norm hp hr hd).le hu (n+1)) 2

omit [Nontrivial E] in
theorem reflectionColumn_read (hc : ‖c‖ < 1) (hd : ‖D‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (e : E →L[ℂ] ℂ) (he : ∀ v, e (D v) = w * e v) (hu : e u = 1) (ρ : ℝ) (n : ℕ) :
    e (reflectionColumn c ρ D u n) = w^2 * (reflectedRatio c ρ w)^(n+1) := by
  rw [reflectionColumn,jump_pow_eval e he,jump_pow_eval e (jumpRatio_eval hc hd hw e he ρ),
    hu,mul_one]

end Goldberg.Surgery
