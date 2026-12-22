import Goldberg.DerivativeBounds.ModeSumChart
import Goldberg.DerivativeBounds.NodeHyperbolic

/-! The logarithmic strip restricted to the circle of geometric mean radius. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular
open scoped Real

def multiplier (p : ℕ) (x : ℂ) : ℂ :=
  2 * (Real.arcosh (K p) : ℂ) * (d p : ℂ) * u p x / (1+u p x)^2

def coord (p : ℕ) (r : ℝ) : ℂ :=
  (p:ℂ) + (d p : ℂ)*((Real.tanh r:ℂ)+I/Real.cosh r)

def weight (p : ℕ) (r : ℝ) : ℂ :=
  ((Real.arcosh (K p)*d p:ℝ):ℂ)/(1+I*Real.sinh r)

def logMid (p : ℕ) (t : ℝ) : ℂ :=
  ((-(π^2/Real.arcosh (K p))/2 : ℝ):ℂ) + t * I

def slope (p : ℕ) (t : ℝ) : ℝ := Real.arcosh (K p) / π * t
def midRadius (p : ℕ) := Real.sqrt (innerRadius (K p))

variable {p : ℕ}

theorem exp_logMid (p : ℕ) (t : ℝ) :
    exp (logMid p t) = midRadius p * exp (t*I) := by
  rw [logMid,exp_add,← Complex.ofReal_exp,midRadius,innerRadius]
  have h (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (x/2)).le,sq,← Real.exp_add,add_halves]
  rw [h]

theorem u_logMid (hp : 1 < p) (t : ℝ) :
    u p (logMid p t) = (Real.exp (slope p t):ℂ)*I := by
  have ha := Complex.ofReal_ne_zero.mpr (Real.arcosh_pos (K_gt hp)).ne'
  have hb := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have eq : -((Real.arcosh (K p) / π : ℝ):ℂ)*I*logMid p t =
      (slope p t : ℂ) + π / 2 * I := by
    unfold slope logMid
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [u,eq,exp_add,exp_pi_div_two_mul_I,Complex.ofReal_exp]

private theorem aux (r : ℝ) :
    let z := (Real.exp r:ℂ)*I
    z+1 ≠ 0 ∧
    (z-1) * (Real.cosh r:ℂ) = ((Real.sinh r:ℂ)+I)*(z+1) ∧
    (1+z)^2 = 2*z*(1+I*Real.sinh r) := by
  dsimp
  constructor
  · exact plus_ne (by simp [Real.exp_pos,-Complex.ofReal_exp])
  have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'
  simp only [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_ofNat]
  constructor <;> field_simp <;> ring_nf <;> simp only [I_sq] <;> ring

theorem τ_logMid (hp : 1 < p) (t : ℝ) : τ p (logMid p t) = coord p (slope p t) := by
  rw [τ,cayley,u_logMid hp,coord]
  obtain ⟨he,h,_⟩ := aux (slope p t)
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (slope p t)).ne'
  rw [Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div,← add_div]
  congr 1
  rw [← mul_div_assoc]
  field_simp
  linear_combination (d p:ℂ) * h

theorem multiplier_logMid (hp : 1 < p) (t : ℝ) :
    multiplier p (logMid p t) = weight p (slope p t) := by
  rw [multiplier,u_logMid hp,weight,Complex.ofReal_mul,(aux _).2.2]
  have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos (slope p t)).ne'
  have hi := I_ne_zero
  have hn : 1+I*Real.sinh (slope p t) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_denom (Real.sinh (slope p t))])
  field_simp

end Goldberg.Node
