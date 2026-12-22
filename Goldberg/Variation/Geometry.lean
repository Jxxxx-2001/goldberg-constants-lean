import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

noncomputable section

namespace Goldberg.Geometry

/-- The coefficient of the complex phase at an active mark. -/
def pole (p c : ℂ) : ℂ := 1 / (p * (p - c)) - (conj p)^2 / (1 - conj p * c)

/-- The same weights as in the first moment condition must occur here. -/
def Q (a b s c : ℂ) (u v w : ℝ) : ℂ :=
  (u : ℂ) * pole a c + (v : ℂ) * pole b c + (w : ℂ) * pole s c

variable {a b s c p : ℂ} {u v w r : ℝ}

private theorem radius_pos (hc : ‖c‖ < r) : 0 < r :=
  lt_of_le_of_lt (norm_nonneg _) hc

private theorem mark_ne (hc : ‖c‖ < r) (hp : ‖p‖ = r) : p ≠ 0 :=
  norm_pos_iff.mp (hp.symm ▸ radius_pos hc : 0 < ‖p‖)

private theorem weighted_inv (hc : ‖c‖ < r) (hp : ‖p‖ = r) (t : ℝ) :
    (t : ℂ) / p = conj ((t : ℂ)*p) / ((r : ℂ)^2) := by
  rw [map_mul, Complex.conj_ofReal, ← hp, ← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hn := mark_ne hc hp
  have hn' : conj p ≠ 0 := by simpa using hn
  field_simp

/-- Balance implies the inverse moment vanishes on a circle. -/
theorem inverse_balance (hc : ‖c‖ < r)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r) :
    (u : ℂ) / a + (v : ℂ) / b + (w : ℂ) / s = 0 := by
  rw [weighted_inv hc ha, weighted_inv hc hb, weighted_inv hc hs,
    ← add_div, ← add_div, ← map_add, ← map_add, hbal, map_zero, zero_div]

/-- The two halves of twice the product have equal norm by conjugation.
No division by s+a or s+b is needed, including for antipodal marks. -/
theorem circle_product_le (hr0 : 0 < r) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r) :
    ‖(s+a)*(s+b)‖ ≤ r * ‖2*s+a+b‖ := by
  have hi : s*a*b*conj (2*s+a+b) = (r : ℂ)^2 * (s*(a+b)+2*a*b) := by
    rw [map_add, map_add, map_mul, map_ofNat]
    calc
      _ = 2*a*b*(s*conj s) + s*b*(a*conj a) + s*a*(b*conj b) := by ring
      _ = _ := by
        simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, hb, hs, Complex.ofReal_pow]
        ring
  have he : ‖s*(a+b)+2*a*b‖ = r * ‖2*s+a+b‖ := by
    have hn := congrArg norm hi
    simp only [norm_mul, norm_pow, Complex.norm_conj, ha, hb, hs, Complex.norm_of_nonneg hr0.le] at hn
    apply mul_left_cancel₀ (pow_ne_zero 2 hr0.ne')
    rw [← hn]
    ring
  have hd : 2 * ((s+a)*(s+b)) = s*(2*s+a+b) + (s*(a+b)+2*a*b) := by ring
  have hu := norm_add_le (s*(2*s+a+b)) (s*(a+b)+2*a*b)
  rw [← hd, norm_mul, Complex.norm_two, norm_mul s, hs, he] at hu
  linarith

end Goldberg.Geometry

end
