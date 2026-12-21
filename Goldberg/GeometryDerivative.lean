import Goldberg.GeometryVelocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

open scoped ComplexConjugate

namespace Goldberg.Geometry

variable {f g : ℝ → ℂ} {x y a b c : ℂ} {t r : ℝ}

private theorem conj_curve (hf : HasDerivAt f x t) :
    HasDerivAt (fun u => conj (f u)) (conj x) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Squared norm differentiated along a real curve, valid at a zero too. -/
theorem norm_sq_curve (hf : HasDerivAt f x t) :
    HasDerivAt (fun u => ‖f u‖^2) (2*(conj (f t)*x).re) t := by
  have hm := hf.fun_mul (conj_curve hf)
  have he : HasDerivAt (fun u => (f u * conj (f u)).re)
      (x * conj (f t) + f t * conj x).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hm
  have hr : (x * conj (f t) + f t * conj x).re = 2*(conj (f t)*x).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hr] at he
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using he

/-- Quotient rule for the disk distance, followed by the real derivative of |·|². -/
theorem delta_sq_curve (hf : HasDerivAt f x t) (hg : HasDerivAt g y t)
    (hd : 1 - conj (f t) * g t ≠ 0) :
    HasDerivAt (fun u => (‖f u - g u‖ / ‖1 - conj (f u) * g u‖)^2)
      (dDeltaSq (f t) (g t) x y) t := by
  have hden := HasDerivAt.const_sub (1 : ℂ) ((conj_curve hf).fun_mul hg)
  have hq := (hf.sub hg).fun_div hden hd
  simpa only [dDeltaSq, Pi.sub_apply, norm_div, mul_neg, sub_neg_eq_add] using norm_sq_curve hq

/-- Specialization to the two moving zeros produced by local surgery. -/
theorem delta_sq_velocity {d : ℂ × ℂ} (hr : r ≤ 0.0255)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hf0 : f 0 = a) (hg0 : g 0 = b)
    (hf : HasDerivAt f (-V a c d) 0) (hg : HasDerivAt g (-V b c d) 0) :
    HasDerivAt (fun u => (‖f u - g u‖ / ‖1 - conj (f u) * g u‖)^2)
      (dDeltaSq a b (-V a c d) (-V b c d)) 0 := by
  have hd : 1 - conj (f 0) * g 0 ≠ 0 := by
    rw [hf0, hg0]
    exact norm_pos_iff.mp (by linarith [denom_lower hr ha hb])
  simpa only [hf0, hg0] using delta_sq_curve hf hg hd

end Goldberg.Geometry
