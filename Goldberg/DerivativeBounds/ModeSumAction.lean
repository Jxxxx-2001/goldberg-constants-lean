import Goldberg.DerivativeBounds.ModeSumChart
import Goldberg.Monodromy.OuterLiftMatrix
import Goldberg.Monodromy.OuterLiftWords
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-! The conjugacy and its precise scale for the word Aᵖ B. -/
noncomputable section
namespace Goldberg.Annular
open Outer Words UpperHalfPlane
open scoped MatrixGroups
set_option maxHeartbeats 800000

def uncayley (p : ℕ) (z : ℂ) : ℂ := ((d p:ℂ)+(z-p))/((d p:ℂ)-(z-p))
def standardRuns (p : ℕ) : Runs := [⟨true,p⟩,⟨false,1⟩]
def standardSL (p : ℕ) := wordSL (standardRuns p)

variable {p : ℕ} {x z : ℂ}

theorem uncayley_den (p : ℕ) (hz : 0 < z.im) : (d p:ℂ)-(z-p) ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp [hz.ne'] at h'

theorem uncayley_im (hp : 1 < p) (hz : 0 < z.im) : 0 < (uncayley p z).im := by
  have h : (uncayley p z).im = 2 * d p * z.im / Complex.normSq ((d p:ℂ)-(z-p)) := by
    simp only [uncayley,Complex.div_im,Complex.add_im,Complex.add_re,Complex.ofReal_im,
      Complex.natCast_im,Complex.sub_im,Complex.sub_re,Complex.ofReal_re]
    ring
  rw [h]
  exact div_pos (mul_pos (mul_pos (by norm_num) (d_pos hp)) hz)
    (Complex.normSq_pos.mpr (uncayley_den p hz))

theorem uncayley_holo (p : ℕ) (hz : 0 < z.im) : DifferentiableAt ℂ (uncayley p) z := by
  have h := (differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (p:ℂ)
  exact (h.const_add _).div (h.const_sub _) (uncayley_den p hz)

theorem cayley_uncayley (hp : 1 < p) (hz : 0 < z.im) : cayley p (uncayley p z) = z := by
  have hn := plus_ne (uncayley_im hp hz)
  have hm := uncayley_den p hz
  unfold cayley
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff hn]
  unfold uncayley
  field_simp
  ring

theorem uncayley_cayley (hp : 1 < p) (hz : 0 < z.im) : uncayley p (cayley p z) = z := by
  have hn := uncayley_den p (cayley_im hp hz)
  have hm := plus_ne hz
  unfold uncayley
  rw [div_eq_iff hn]
  unfold cayley
  field_simp
  ring

private theorem uncayley_scale (p : ℕ) (z : ℂ) :
    conjugacy (-2) 1 (-K p-2*d p) (-K p+2*d p) z = (8*d p:ℂ) * uncayley p z := by
  unfold conjugacy uncayley K
  push_cast
  have he : -2 * z + 1 - (-(2*(p:ℂ)-1) + 2*(d p:ℂ)) =
      -2 * ((d p:ℂ)+(z-p)) := by ring
  have hf : -2 * z + 1 - (-(2*(p:ℂ)-1) - 2*(d p:ℂ)) =
      2 * ((d p:ℂ)-(z-p)) := by ring
  rw [he,hf,neg_mul (2:ℂ) ((d p:ℂ)+(z-p)),neg_div,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  ring

theorem standardSL_action (p : ℕ) (w : ℍ) :
    ((standardSL p • w : ℍ):ℂ) =
      ((↑(1-4*(p:ℝ)) : ℂ) * w + ↑(2*(p:ℝ))) / ((↑(-2:ℝ):ℂ) * w + ↑(1:ℝ)) := by
  have he : entries (standardSL p) = ⟨1-4*(p:ℤ),2*p,-2,1⟩ := by
    rw [standardSL,entries_wordSL]
    simp [standardRuns,runMatrix,evalRun,powA,powB,ZMatrix.mul,ZMatrix.one]
    ring
  simp only [entries,ZMatrix.mk.injEq] at he
  rw [coe_specialLinearGroup_apply,he.1,he.2.1,he.2.2.1,he.2.2.2]
  simp

theorem uncayley_action (hp : 1 < p) (w : ℍ) :
    uncayley p ((standardSL p • w:ℍ):ℂ) =
      (Real.exp (2*Real.arcosh (K p)):ℂ) * uncayley p w := by
  have hk := K_gt hp
  have he : (-K p-2*d p)^2 = Real.exp (2*Real.arcosh (K p)) := by
    have hs : Real.sqrt ((K p)^2-1) = 2*d p := by
      rw [show (K p)^2-1 = (2*d p)^2 by rw [mul_pow,d_sq hp,K]; ring]
      exact Real.sqrt_sq (by have := d_pos hp; positivity)
    rw [two_mul (Real.arcosh (K p)),Real.exp_add,Real.exp_arcosh hk.le,hs]
    ring
  have ht : -K p-2*d p + (-K p+2*d p) = 1-4*(p:ℝ)+1 := by unfold K; ring
  have hd : (-K p-2*d p) * (-K p+2*d p) = 1 := by
    unfold K
    linear_combination -4 * d_sq hp
  have h := conjugacy_action (by norm_num : (-2:ℝ) ≠ 0)
    (show (1-4*(p:ℝ))*1-2*(p:ℝ)*(-2) = 1 by ring)
    ht hd w.im_pos (standardSL p • w).im_pos (standardSL_action p w)
  rw [uncayley_scale,uncayley_scale,he,mul_left_comm] at h
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr (d_pos hp).ne')) h

theorem τ_shift (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) :
    ofComplex (τ p (x + period)) = standardSL p • ofComplex (τ p x) := by
  let w := ofComplex (τ p x)
  have hw : (w:ℂ) = τ p x := by
    unfold w
    rw [ofComplex_apply_of_im_pos (τ_im hp hx)]
  have hs : τ p (x + period) = (standardSL p • w:ℍ) := by
    rw [← cayley_uncayley hp (standardSL p • w).im_pos,uncayley_action hp,hw,τ,τ,
      uncayley_cayley hp (u_im hp hx),u_shift]
  rw [hs,ofComplex_apply]

end Goldberg.Annular
