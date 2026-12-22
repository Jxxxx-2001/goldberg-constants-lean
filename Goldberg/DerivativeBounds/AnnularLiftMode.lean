import Goldberg.DerivativeBounds.AnnularCircle
import Goldberg.DerivativeBounds.AnnularMode

/-! Specialize the two geometric majorants to the Laurent coefficients of
an arbitrary degree-one annular lift. The parameter k can have either sign. -/
noncomputable section
namespace Goldberg.Annular
open PowerSeries Set

def posInput (l : ℤ → ℂ) (t : ℝ) (k : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n ↦ if n = 0 then 0 else (k : ℂ) * l n * (t : ℂ)^n)
def negInput (l : ℤ → ℂ) (t : ℝ) (k : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n ↦ if n = 0 then 0 else (k : ℂ) * l (-(n : ℤ)) / (t : ℂ)^n)
def liftMode (l : ℤ → ℂ) (t : ℝ) (k : ℤ) (c : ℂ) : ℂ → ℂ :=
  projectedMode t k c (posInput l t k) (negInput l t k)

theorem liftMode_derivative_le
    {L : ℂ → ℂ} {r ρ J P S E amp t R : ℝ} {k : ℤ} {j : ℕ} {c z : ℂ}
    (D : ℕ) (hr : 0 < r) (hrt : r < t) (ht : t < 1) (hρ : ρ ∈ Ioo r 1)
    (hJ : 0 < J) (hL : ∀ w : ℂ, ‖w‖ ∈ Ioo r 1 → DifferentiableAt ℂ L w)
    (hG : ∀ w : ℂ, ‖w‖ ∈ Ioo r 1 → ‖w * Complex.exp (L w)‖ ∈ Ioo J 1)
    (hP : let ξ := -(circularLaurentCoeff L ρ 0).re
          2 * (ξ + r * (Real.log (r/J) - ξ)) / (1 - r^2) ≤ P)
    (hS : let ξ := -(circularLaurentCoeff L ρ 0).re
          2 * (Real.log (r/J) - ξ + r * ξ) / (1 - r^2) ≤ S)
    (hE : Real.exp (P*t/(1-t) + S*r/(t-r)) ≤ E)
    (hk : ‖(k : ℂ)‖ = (j : ℝ)) (hc : ‖c‖ ≤ amp) (hz : ‖z‖ ≤ R) (hRt : 2*R < t) :
    let F := liftMode (circularLaurentCoeff L ρ) t k c
    DifferentiableAt ℂ F z ∧ ‖deriv F z‖ ≤ amp / t *
      (E^j - ∑ i ∈ (Finset.range (D+1)).product (Finset.range (D+1)),
        geometricExpCoeff (j*P) t i.1 * geometricExpCoeff (j*S) (r/t) i.2 *
          (1 - projectionWeight (R/t) (k + (i.1 : ℤ) - i.2))) := by
  let l := circularLaurentCoeff L ρ
  have ht₀ := hr.trans hrt
  have hm (n : ℕ) : ‖l (n+1 : ℕ)‖ ≤ P ∧ ‖l (-((n+1 : ℕ) : ℤ))‖ ≤ S * r ^ (n+1) :=
    circularLiftCoefficientBounds hr (hrt.trans ht) hρ hJ hL hG (Nat.succ_pos n) hP hS
  have hp : 0 ≤ P := (norm_nonneg _).trans (hm 0).1
  have hs : 0 ≤ S := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hm 0).2) (by positivity)
  have ha (i : ℕ) : ‖coeff (i+1) (posInput l t k)‖ ≤ j * P * t ^ (i+1) := by
    simp only [posInput, coeff_mk, Nat.succ_ne_zero, ite_false, norm_mul, norm_pow, hk,
      Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm i).1 (Nat.cast_nonneg _)) (by positivity)
  have hb (i : ℕ) : ‖coeff (i+1) (negInput l t k)‖ ≤ j * S * (r/t) ^ (i+1) := by
    simp only [negInput, coeff_mk, Nat.succ_ne_zero, ite_false, norm_div, norm_mul,
      norm_pow, hk, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    rw [div_pow, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm i).2 (Nat.cast_nonneg _)) (by positivity)
  have he : Real.exp (j*P*t/(1-t) + j*S*(r/t)/(1-r/t)) ≤ E ^ j := by
    have hid : (j:ℝ)*P*t/(1-t) + j*S*(r/t)/(1-r/t) =
        j * (P*t/(1-t) + S*r/(t-r)) := by
      rw [show 1 - r/t = (t-r)/t by field_simp]
      have htr := sub_pos.mpr hrt
      have ht1 := sub_pos.mpr ht
      field_simp
    rw [hid, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hE j
  exact projectedMode_derivative_le D ht₀ hz hRt (by positivity) ht₀.le ht
    (by positivity) (by positivity) ((div_lt_one ht₀).mpr hrt)
    (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [posInput])
    (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [negInput])
    ha hb hc he

end Goldberg.Annular
