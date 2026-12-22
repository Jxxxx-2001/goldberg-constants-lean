import Goldberg.Variation.GeometryVelocity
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

end Goldberg.Geometry
