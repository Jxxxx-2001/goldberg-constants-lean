import Goldberg.DerivativeBounds.NodeMiddle
import Goldberg.DerivativeBounds.NodeCoord
import Goldberg.DerivativeBounds.NodeThetaSymmetry
import Goldberg.DerivativeBounds.NodeActual

/-! Symmetry and finite evaluations for the actual middle circle. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular Set
open scoped Real ComplexConjugate

def ProductAt (b : Bool) (T z : ℂ) :=
  if b then T * jacobiTheta (z+1)^4 else -T * jacobiTheta z^4

def Signal (p : ℕ) (b : Bool) (D : ℂ → ℂ) : Prop :=
  ∀ x ∈ band (innerRadius (K p)), D (exp x) = ProductAt b (multiplier p x) (τ p x)

variable {p : ℕ} {b : Bool} {D : ℂ → ℂ}

theorem rad_mem (hp : 1 < p) : midRadius p ∈ Ioo (innerRadius (K p)) 1 := by
  apply middle_mem (Real.exp_pos _)
  rw [Real.exp_lt_one_iff,neg_lt_zero]
  exact div_pos (by positivity) (Real.arcosh_pos (K_gt hp))

theorem logMid_mem (hp : 1 < p) (t : ℝ) : logMid p t ∈ band (innerRadius (K p)) := by
  change ‖exp _‖ ∈ Ioo _ _
  rw [exp_logMid,norm_mul,norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ midRadius p from Real.sqrt_nonneg _),mul_one]
  exact rad_mem hp

theorem Signal.mid (h : Signal p b D) (hp : 1 < p) (t : ℝ) :
    D (midRadius p * exp (t*I)) =
      ProductAt b (weight p (slope p t)) (coord p (slope p t)) := by
  rw [← exp_logMid,h _ (logMid_mem hp t),multiplier_logMid hp,τ_logMid hp]

theorem circle_rep {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, z = exp (t*I) := by
  refine ⟨arg z,?_⟩
  simpa only [hz,ofReal_one,one_mul] using (Complex.norm_mul_exp_arg_mul_I z).symm

theorem Signal.symm (h : Signal p b D) (hp : 1 < p) : symmAt D (midRadius p) := by
  intro z hz
  obtain ⟨t,rfl⟩ := circle_rep hz
  have h1 : coord p (slope p (-t)) = 2*(p:ℂ)-conj (coord p (slope p t)) := by
    rw [show slope p (-t) = -slope p t by simp [slope]]
    simp only [coord,Real.tanh_neg,Real.cosh_neg,ofReal_neg,map_add,map_mul,
      map_natCast,conj_ofReal,map_div₀,conj_I]
    ring
  have h2 : weight p (slope p (-t)) = conj (weight p (slope p t)) := by
    rw [show slope p (-t) = -slope p t by simp [slope]]
    simp only [weight,Real.sinh_neg,ofReal_neg,map_div₀,map_add,map_one,
      conj_ofReal,map_mul,conj_I,neg_mul,mul_neg]
  rw [← exp_conj,map_mul,conj_I,conj_ofReal,mul_neg,← neg_mul,← ofReal_neg,
    h.mid hp,h.mid hp,h1,h2]
  cases b <;> simp only [ProductAt, Bool.false_eq_true,↓reduceIte,
    theta_symmetry,theta_symmetry_four,map_mul,map_pow,map_neg]

theorem K₂ : K 2 = 3 := by norm_num [K]
theorem K₃ : K 3 = 5 := by norm_num [K]
theorem d₂ : d 2 = Real.sqrt 2 := by norm_num [d]
theorem d₃ : d 3 = Real.sqrt 6 := by norm_num [d]

theorem Signal.fifth (h : Signal 3 b D) (j : ℕ) :
    D (Real.sqrt (innerRadius 5)*ζ₅^j) = ProductAt b (Tval j) (τval j) := by
  have he : ζ₅^j = exp (((j*(2*π/5):ℝ):ℂ)*I) := by
    rw [← ζ₅_exp,← exp_nat_mul,ofReal_mul,ofReal_natCast,mul_assoc]
  have hs : slope 3 (j*(2*π/5)) = v j := by
    rw [slope,K₃,v]
    have := Real.pi_pos
    field_simp
  rw [he,show Real.sqrt (innerRadius 5) = midRadius 3 by rw [midRadius,K₃]]
  change D (midRadius 3 * _) = _
  rw [h.mid (by decide),hs,coord,weight,d₃,K₃]
  norm_num [τval,Tval]

end Goldberg.Node
