import Goldberg.Monodromy.OuterLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The coordinate τ on the logarithmic strip of the fixed annulus. -/
noncomputable section
namespace Goldberg.Annular
open Set
open Outer (period)

def K (p : ℕ) : ℝ := 2 * (p:ℝ) - 1
def d (p : ℕ) : ℝ := Real.sqrt ((p:ℝ) * ((p:ℝ)-1))
def u (p : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (-((Real.arcosh (K p) / Real.pi : ℝ):ℂ) * Complex.I * x)
def cayley (p : ℕ) (z : ℂ) : ℂ := (p:ℂ) + (d p:ℂ) * (z-1)/(z+1)
def τ (p : ℕ) (x : ℂ) : ℂ := cayley p (u p x)
def band (J : ℝ) : Set ℂ := {x | ‖Complex.exp x‖ ∈ Ioo J 1}

variable {p : ℕ} {x : ℂ}

theorem K_gt (hp : 1 < p) : 1 < K p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp
  unfold K
  linarith

theorem d_pos (hp : 1 < p) : 0 < d p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp
  exact Real.sqrt_pos_of_pos (mul_pos (by positivity) (sub_pos.mpr h))

theorem d_sq (hp : 1 < p) : d p ^ 2 = (p:ℝ) * ((p:ℝ)-1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp
  exact Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))

theorem u_shift (p : ℕ) (x : ℂ) :
    u p (x + period) = (Real.exp (2*Real.arcosh (K p)):ℂ) * u p x := by
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold u period
  rw [mul_add,Complex.exp_add,mul_comm,Complex.ofReal_exp]
  congr 2
  push_cast
  have h := Complex.I_sq
  field_simp
  ring_nf
  simp [h]

theorem u_im (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) : 0 < (u p x).im := by
  have ha := Real.arcosh_pos (K_gt hp)
  have hπ := Real.pi_pos
  change innerRadius (K p) < ‖Complex.exp x‖ ∧ ‖Complex.exp x‖ < 1 at hx
  rw [innerRadius,Complex.norm_exp,Real.exp_lt_exp,Real.exp_lt_one_iff] at hx
  have he : (-((Real.arcosh (K p)/Real.pi:ℝ):ℂ) * Complex.I * x).im =
      Real.arcosh (K p)/Real.pi * (-x.re) := by
    simp [Complex.mul_im]
  rw [u,Complex.exp_im,he]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (div_pos ha hπ) (neg_pos.mpr hx.2)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hπ]
  have h := (lt_div_iff₀ ha).mp (show -x.re < Real.pi^2 / Real.arcosh (K p) by linarith [hx.1])
  nlinarith

theorem plus_ne {z : ℂ} (hz : 0 < z.im) : z + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [hz.ne'] at this

theorem cayley_im (hp : 1 < p) {z : ℂ} (hz : 0 < z.im) :
    0 < (cayley p z).im := by
  have h : (cayley p z).im = 2 * d p * z.im / Complex.normSq (z+1) := by
    simp only [cayley,Complex.div_im,Complex.add_im,Complex.add_re,Complex.natCast_im,Complex.ofReal_im,
      Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.sub_re,Complex.one_im,
      Complex.one_re,Complex.ofReal_re]
    ring
  rw [h]
  exact div_pos (mul_pos (mul_pos (by norm_num) (d_pos hp)) hz)
    (Complex.normSq_pos.mpr (plus_ne hz))

theorem τ_im (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) : 0 < (τ p x).im :=
  cayley_im hp (u_im hp hx)

theorem τ_holo (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) :
    DifferentiableAt ℂ (τ p) x := by
  have hu : DifferentiableAt ℂ (u p) x :=
    ((differentiableAt_id (𝕜 := ℂ) (x := x)).const_mul _).cexp
  exact ((((hu.sub_const 1).const_mul (d p:ℂ)).div (hu.add_const 1)
    (plus_ne (u_im hp hx))).const_add (p:ℂ))

end Goldberg.Annular
