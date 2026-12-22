import Goldberg.DerivativeBounds.NodeGammaBounds

/-! The three explicit constants for the majorant of the circle means. -/
noncomputable section
namespace Goldberg.Node
open Annular Real

theorem outer_three :
    7/5 * ((2*d 3 + arcosh (K 3) * cos (gamma 3)) / (d 3 * sin (gamma 3)^2)) ≤ 66 := by
  have hs := sin_gamma (p := 3) (Or.inr rfl)
  have hd := d_pos (p := 3) (by decide)
  have hD := mul_le_mul d_three.1 (pow_le_pow_left₀ (by norm_num) trig_three.1 2)
    (by positivity) hd.le
  have hA := mul_le_mul alpha_three.2 (cos_le_one (gamma 3))
    (cos_gamma (p := 3) (Or.inr rfl)).le (by norm_num)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [d_three.2]

theorem inner_two :
    7/5 * (π * d 2 / sin (gamma 2) +
      (2*d 2 - arcosh (K 2) * cos (gamma 2)) / (d 2 * sin (gamma 2)^2)) ≤ 59 := by
  have hs := sin_gamma (p := 2) (Or.inl rfl)
  have hd := d_pos (p := 2) (by decide)
  have hD := mul_le_mul d_two.1 (pow_le_pow_left₀ (by norm_num) trig_two.1 2)
    (by positivity) hd.le
  have hA := mul_le_mul alpha_two.1 trig_two.2 (by norm_num)
    (show 0 ≤ arcosh (K 2) by linarith [alpha_two.1])
  have h₁ : π * d 2 / sin (gamma 2) ≤ 22.36 := by
    rw [div_le_iff₀ hs]
    linarith [mul_le_mul pi_lt_d6.le d_two.2 hd.le (by norm_num),trig_two.1]
  have h₂ : (2*d 2 - arcosh (K 2) * cos (gamma 2)) / (d 2 * sin (gamma 2)^2) ≤ 19.71 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [d_two.2]
  linarith

theorem inner_three :
    7/5 * (π * d 3 / sin (gamma 3) +
      (2*d 3 - arcosh (K 3) * cos (gamma 3)) / (d 3 * sin (gamma 3)^2)) ≤ 66 := by
  have hs := sin_gamma (p := 3) (Or.inr rfl)
  have hd := d_pos (p := 3) (by decide)
  have hD := mul_le_mul d_three.1 (pow_le_pow_left₀ (by norm_num) trig_three.1 2)
    (by positivity) hd.le
  have hA := mul_le_mul alpha_three.1 trig_three.2 (by norm_num)
    (show 0 ≤ arcosh (K 3) by linarith [alpha_three.1])
  have h₁ : π * d 3 / sin (gamma 3) ≤ 29.91 := by
    rw [div_le_iff₀ hs]
    linarith [mul_le_mul pi_lt_d6.le d_three.2 hd.le (by norm_num),trig_three.1]
  have h₂ : (2*d 3 - arcosh (K 3) * cos (gamma 3)) / (d 3 * sin (gamma 3)^2) ≤ 16.56 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [d_three.2]
  linarith

end Goldberg.Node
