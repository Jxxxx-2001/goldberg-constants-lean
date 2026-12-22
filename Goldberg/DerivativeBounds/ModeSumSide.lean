import Goldberg.DerivativeBounds.ModeSumProduct
import Goldberg.DerivativeBounds.ModeSumTail
import Goldberg.DerivativeBounds.ModeSumLaurent

/-! Signed modes of the actual lifted logarithm Φ ∘ G. -/
noncomputable section
namespace Goldberg.Annular

def directional (pos : Bool) (J : ℝ) (w : ℂ) : ℂ := if pos then w else (J:ℂ)/w

def basePoint (L : ℂ → ℂ) (t : ℝ) : ℂ := (t : ℂ) * Complex.exp (circularLaurentCoeff L t 0)

theorem directional_mul (pos : Bool) (J : ℝ) (j : ℕ) {A u y : ℂ} :
    directional pos J A ^ j *
      (u ^ signedIndex pos j * Complex.exp ((signedIndex pos j : ℂ) * y)) =
    directional pos J (A * u * Complex.exp y) ^ j := by
  rw [Complex.exp_int_mul]
  cases pos
  · simp only [signedIndex,directional,Bool.false_eq_true,ite_false,zpow_neg,
      zpow_natCast,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  · simp only [signedIndex,directional,ite_true,zpow_natCast,mul_pow,mul_assoc]

theorem base_pos (L : ℂ → ℂ) {t : ℝ} (ht : 0 < t) (J : ℝ) :
    ‖directional true J (basePoint L t)‖ = t * Real.exp (-xi L t) := by
  simp [directional,basePoint,Complex.norm_exp,Real.norm_of_nonneg ht.le,xi]

theorem base_neg (L : ℂ → ℂ) {t J r : ℝ} (ht : 0 < t) (hj : 0 < J) (hr : 0 < r) :
    ‖directional false J (basePoint L t)‖ = r/t * Real.exp (xi L t - Real.log (r/J)) := by
  simp only [directional,Bool.false_eq_true,ite_false,basePoint,norm_div,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hj.le,Complex.norm_exp,
    xi,Real.exp_sub,Real.exp_neg,Real.exp_log (div_pos hr hj)]
  have hp := Real.exp_pos (circularLaurentCoeff L t 0).re
  field_simp

namespace LiftControl
variable {L : ℂ → ℂ} {r J t P S E : ℝ} (h : LiftControl L r J t P S E)
variable {Φ : ℂ → ℂ} {U C s a b : ℝ} {pos : Bool}

def signedMode (h : LiftControl L r J t P S E) (Φ : ℂ → ℂ) (pos : Bool) (i : ℕ) :
    Modes (ℕ × ℕ) :=
  h.single pos (i+1) (phiCoeff Φ J pos (i+1) * directional pos J (basePoint L t) ^ (i+1))

theorem eval_signedMode (Φ : ℂ → ℂ) (pos : Bool) (i : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    (h.signedMode Φ pos i).eval u =
      phiCoeff Φ J pos (i+1) *
        directional pos J ((t:ℂ)*u*Complex.exp (L ((t:ℂ)*u))) ^ (i+1) := by
  rw [signedMode,h.eval_single pos _ _ hu,mul_assoc,directional_mul pos J _]
  have he : basePoint L t * u * Complex.exp (L ((t:ℂ)*u) - circularLaurentCoeff L t 0)
      = (t:ℂ)*u*Complex.exp (L ((t:ℂ)*u)) := by
    rw [basePoint,Complex.exp_sub]
    have hne := Complex.exp_ne_zero (circularLaurentCoeff L t 0)
    field_simp
  rw [he]

private theorem scalar_bound
    (hp : ∀ j : ℕ, 0 < j → ‖phiCoeff Φ J pos j‖ ≤ amplitude C U a b j)
    (hb : ‖directional pos J (basePoint L t)‖ ≤ s) (i : ℕ) :
    ‖phiCoeff Φ J pos (i+1) * directional pos J (basePoint L t) ^ (i+1)‖ ≤
      amplitude C U a b (i+1) * s^(i+1) := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul (hp _ (Nat.succ_pos _))
    (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)
    ((norm_nonneg _).trans (hp _ (Nat.succ_pos _)))

theorem side_control (hU : 0 < U) (hC : 0 < C) (hs : 0 < s) (hz : s*E/U < 1)
    (hp : ∀ j : ℕ, 0 < j → ‖phiCoeff Φ J pos j‖ ≤ amplitude C U a b j)
    (hb : ‖directional pos J (basePoint L t)‖ ≤ s) :
    SideControl (h.signedMode Φ pos) U C E s a b := by
  refine ⟨hC,hU,hs,h.E_pos,hz,?_⟩
  intro i
  exact (h.mass_single pos (i+1) _).trans
    (mul_le_mul_of_nonneg_right (scalar_bound hp hb i) (pow_nonneg h.E_pos.le _))

theorem side_bound {R : ℝ} {z : ℂ} (N D : ℕ) (hN : 2 ≤ N)
    (hR : ‖z‖ ≤ R) (hRt : 2*R < t)
    (hc : SideControl (h.signedMode Φ pos) U C E s a b)
    (hp : ∀ j : ℕ, 0 < j → ‖phiCoeff Φ J pos j‖ ≤ amplitude C U a b j)
    (hb : ‖directional pos J (basePoint L t)‖ ≤ s) :
    ‖(Modes.blocks (h.signedMode Φ pos) hc.summable_mass).dproj t z‖ ≤
      sideBound r R U t C P S E s N D pos a b := by
  apply hc.derivative_bound N D pos h.tpos (by linarith) hN
  intro i _
  exact h.dproj_single_le pos (i+1) D hR hRt (scalar_bound hp hb i)
end LiftControl
end Goldberg.Annular
