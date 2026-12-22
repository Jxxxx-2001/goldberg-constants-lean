import Goldberg.DerivativeBounds.NodeCoord
import Goldberg.DerivativeBounds.NodeGamma

/-! Pointwise integrands at both coefficient circles. Absolute values in
the multiplier formula use the positivity of sin γ. -/
noncomputable section
namespace Goldberg.Node
open Annular
open scoped Real

variable {p : ℕ}

theorem u_polar (p : ℕ) (s t : ℝ) :
    u p ((s:ℂ) + t * Complex.I) =
      Complex.exp ((slope p t:ℂ) + ((-Real.arcosh (K p) * s / π:ℝ):ℂ) * Complex.I) := by
  rw [u,slope]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem polar_norm {z : ℂ} {v γ : ℝ} (he : z = Complex.exp ((v:ℂ)+γ*Complex.I)) :
    ‖z‖ = Real.exp v ∧ z.im = Real.exp v * Real.sin γ ∧
      Complex.normSq (z+1) = 2 * Real.exp v * (Real.cosh v + Real.cos γ) := by
  have hn : ‖z‖ = Real.exp v := by rw [he,Complex.norm_exp]; simp
  have hr : z.re = Real.exp v * Real.cos γ := by rw [he,Complex.exp_re]; simp
  have hi : z.im = Real.exp v * Real.sin γ := by rw [he,Complex.exp_im]; simp
  refine ⟨hn,hi,?_⟩
  rw [Complex.normSq_add,Complex.normSq_eq_norm_sq z,hn,Complex.normSq_one,map_one,mul_one,hr,
    Real.cosh_eq,Real.exp_neg]
  have h := Real.exp_pos v
  field_simp

theorem mean_point (hp : 1 < p) {x : ℂ} {v γ : ℝ}
    (he : u p x = Complex.exp ((v:ℂ)+γ*Complex.I))
    (hs : 0 < Real.sin γ) :
    (τ p x).im = d p * Real.sin γ / (Real.cosh v + Real.cos γ) ∧
      ‖multiplier p x‖ = Real.arcosh (K p) * (τ p x).im / Real.sin γ := by
  obtain ⟨hn,hi,hd⟩ := polar_norm he
  have hv := Real.exp_pos v
  have ha := Real.arcosh_pos (K_gt hp)
  have hd' := d_pos hp
  have hc : (τ p x).im = 2 * d p * (u p x).im / Complex.normSq (u p x+1) := by
    simp only [τ,cayley,Complex.div_im,Complex.add_im,Complex.add_re,Complex.ofReal_im,
      Complex.natCast_im,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.sub_re,
      Complex.one_im,Complex.one_re,Complex.ofReal_re]
    ring
  constructor
  · rw [hc,hi,hd]
    rw [show 2*d p*(Real.exp v*Real.sin γ) = 2*Real.exp v*(d p*Real.sin γ) by ring,
      mul_div_mul_left _ _ (by positivity)]
  · rw [multiplier,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg ha.le,Complex.norm_real,Real.norm_of_nonneg hd'.le,hn,
      norm_pow,add_comm (1:ℂ),← Complex.normSq_eq_norm_sq,hc,hi]
    field_simp

theorem mean_outer (hp : 1 < p) (hs : 0 < Real.sin (gamma p)) (t : ℝ) :
    let x := (Real.log 0.7 : ℂ) + t * Complex.I
    (τ p x).im = d p * Real.sin (gamma p) / (Real.cosh (slope p t) + Real.cos (gamma p)) ∧
      ‖multiplier p x‖ = Real.arcosh (K p) * (τ p x).im / Real.sin (gamma p) :=
  mean_point hp (u_polar p _ t) hs

theorem mean_inner (hp : 1 < p) (hs : 0 < Real.sin (gamma p)) (t : ℝ) :
    let x := (Real.log (innerRadius (K p)/0.7) : ℂ) + t * Complex.I
    (τ p x).im = d p * Real.sin (gamma p) / (Real.cosh (slope p t) - Real.cos (gamma p)) ∧
      ‖multiplier p x‖ = Real.arcosh (K p) * (τ p x).im / Real.sin (gamma p) := by
  have h := u_polar p (Real.log (innerRadius (K p)/0.7)) t
  have he : -Real.arcosh (K p) * Real.log (innerRadius (K p)/0.7) / π = π - gamma p := by
    have ha := Real.arcosh_pos (K_gt hp)
    rw [gamma,innerRadius,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
    field_simp
    ring
  rw [he] at h
  have h' := mean_point hp h (by rw [Real.sin_pi_sub]; exact hs)
  rw [Real.sin_pi_sub,Real.cos_pi_sub,← sub_eq_add_neg] at h'
  exact h'

end Goldberg.Node
