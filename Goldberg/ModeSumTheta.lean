import Goldberg.ModeSumLambda
import Goldberg.ModeSumEuler
import Goldberg.NodeCoord
import Goldberg.NodeMiddle

/-! The differentiated covering on the entire strip. -/
noncomputable section
namespace Goldberg.Annular
open Outer UpperHalfPlane Set Node
open scoped Real
variable {p : ℕ} {L M : C(ℍ,ℂ)} {x : ℂ}

theorem deriv_τ (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) :
    π * Complex.I * deriv (τ p) x = multiplier p x := by
  let k := -((Real.arcosh (K p)/π:ℝ):ℂ) * Complex.I
  have hu : HasDerivAt (u p) (u p x * k) x := (hasDerivAt_const_mul (x := x) k).cexp
  have ht := ((((hu.sub_const 1).const_mul (d p:ℂ)).fun_div (hu.add_const 1)
    (plus_ne (u_im hp hx))).const_add (p:ℂ)).deriv
  change deriv (τ p) x = _ at ht
  rw [ht,multiplier,add_comm (1:ℂ)]
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn := plus_ne (u_im hp hx)
  dsimp only [k]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem chartLog_deriv {b : Bool} (hp : 1 < p) (hL : LambdaLog b L)
    (hx : x ∈ band (innerRadius (K p))) :
    deriv (fun t => L (ofComplex (τ p t))) x =
      deriv (fun t => L (ofComplex t)) (τ p x) * deriv (τ p) x :=
  ((log_holo hL (τ_im hp hx)).hasDerivAt.comp x (τ_holo hp hx).hasDerivAt).deriv

theorem LambdaTheta.shifted_Y (hl : LambdaTheta) (hp : 1 < p) (hL : LambdaLog true L)
    (hx : x ∈ band (innerRadius (K p))) :
    shifted p (Y p L) (Complex.exp x) = multiplier p x * jacobiTheta (τ p x + 1)^4 := by
  rw [shifted,Complex.ofReal_natCast,add_comm,euler_Y hp hL hx,chartLog_deriv hp hL hx,
    hl.logY hL (τ_im hp hx),← deriv_τ hp hx]
  ring

theorem LambdaTheta.shifted_ZY (hl : LambdaTheta) (hp : 1 < p)
    (hL : LambdaLog true L) (hM : LambdaLog false M)
    (hx : x ∈ band (innerRadius (K p))) :
    shifted (1-p) (fun w => Z p M w - Y p L w) (Complex.exp x) =
      -multiplier p x * jacobiTheta (τ p x)^4 := by
  rw [shifted,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast,add_comm,
    euler_ZY hp hL hM hx,chartLog_deriv hp hM hx,chartLog_deriv hp hL hx,
    ← sub_mul,hl.logZY hL hM (τ_im hp hx),← deriv_τ hp hx]
  ring

theorem shifted_sub (hp : 1 < p) (hL : LambdaLog true L) (hM : LambdaLog false M)
    {w : ℂ} (hw : ‖w‖ ∈ Ioo (innerRadius (K p)) 1) :
    shifted 1 (Z p M) w =
      shifted p (Y p L) w + shifted (1-p) (fun z => Z p M z - Y p L z) w := by
  unfold shifted euler
  have h : deriv (fun z => Z p M z - Y p L z) w =
      deriv (Z p M) w - deriv (Y p L) w :=
    deriv_sub ((model_Z hp hM).1 w hw) ((model_Y hp hL).1 w hw)
  rw [h,Complex.ofReal_sub]
  ring

end Goldberg.Annular
