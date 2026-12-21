import Goldberg.NodeEvaluations
import Goldberg.NodeExponent
import Goldberg.NodeHyperbolic

/-! Unconditional evaluation of both theta products at the two p=3 nodes. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

theorem τval_pos (j : ℕ) : 0 < (τval j).im := by
  simp only [τval,add_im,ofReal_im,im_ofReal_mul,div_ofReal_im,I_im,
    show (3:ℂ).im = 0 by norm_num,zero_add]
  exact mul_pos (by positivity) (one_div_pos.mpr (Real.cosh_pos _))

theorem nome (j : ℕ) : exp (π*I*τval j) = exp ((X j : ℂ) + Yarg j * I) := by
  have h : (π:ℂ)*I*τval j = ((X j : ℂ)+Yarg j*I) + 2*π*I + 2*π*I := by
    unfold τval X Yarg
    push_cast
    have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (v j)).ne'
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [h,exp_add,exp_two_pi_mul_I,mul_one,exp_add,exp_two_pi_mul_I,mul_one]

theorem eval_a :
    ‖Tval 1 * jacobiTheta (τval 1+1) ^ 4 - D₁a‖ ≤ 0.000005 ∧
    ‖-Tval 1 * jacobiTheta (τval 1) ^ 4 - D₃a‖ ≤ 0.000005 :=
  node_a (τval_pos _) (nome _) (exp_a xy_a.1 xy_a.2) T_a

theorem eval_b :
    ‖Tval 2 * jacobiTheta (τval 2+1) ^ 4 - D₁b‖ ≤ 0.000005 ∧
    ‖-Tval 2 * jacobiTheta (τval 2) ^ 4 - D₃b‖ ≤ 0.000005 :=
  node_b (τval_pos _) (nome _) (exp_b xy_b.1 xy_b.2) T_b

theorem ζ₅_exp : exp (((2*π/5:ℝ):ℂ)*I) = ζ₅ := by
  have hr : Real.cos (2*π/5) = x₅ := by
    rw [show 2*π/5 = 2*(π/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
    unfold x₅
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hi : Real.sin (2*π/5) = y₅ := by
    have h := Real.sin_sq_add_cos_sq (2*π/5)
    rw [hr] at h
    have hp : 0 < Real.sin (2*π/5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [y₅,show 1-x₅^2 = Real.sin (2*π/5)^2 by linarith,Real.sqrt_sq hp.le]
  apply Complex.ext <;> simp [exp_re,exp_im,ζ₅,hr,hi,-Complex.ofReal_div,-Complex.ofReal_mul]

end Goldberg.Node

#print axioms Goldberg.Node.eval_a
#print axioms Goldberg.Node.eval_b
