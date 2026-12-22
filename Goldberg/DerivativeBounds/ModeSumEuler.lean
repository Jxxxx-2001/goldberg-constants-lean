import Goldberg.DerivativeBounds.ModeSumLog
import Goldberg.DerivativeBounds.NodeDerivative

/-! Euler derivatives of the descended logarithms. The identities hold on
the entire strip, including all values above the negative real axis. -/
noncomputable section
namespace Goldberg.Annular
open Outer UpperHalfPlane Set Node
open scoped Topology
variable {p : ℕ} {L M : C(ℍ,ℂ)} {x : ℂ}

theorem euler_descend {D : ℂ → ℂ} {a : ℂ} {J : ℝ}
    (hj : 0 < J) (hx : x ∈ band J)
    (hD : ∀ t ∈ band J, DifferentiableAt ℂ D t)
    (hp : ∀ t ∈ band J, D (t + period) - D t = a * period) :
    euler (fun w => D (Complex.log w) - a * Complex.log w) (Complex.exp x) + a =
      deriv D x := by
  let F (z : ℂ) := D z - a * z
  have hd (t : ℂ) (ht : t ∈ band J) : DifferentiableAt ℂ F t :=
    (hD t ht).sub ((differentiableAt_id (𝕜 := ℂ) (x := t)).const_mul a)
  have hper (t : ℂ) (ht : t ∈ band J) : F (t + period) = F t := by
    unfold F
    rw [sub_eq_iff_eq_add.mp (hp t ht),mul_add]
    ring
  let G (w : ℂ) := F (Complex.log w)
  have hg : DifferentiableAt ℂ G (Complex.exp x) := descend_holo hj hd hper _ hx
  have ho : IsOpen (band J) :=
    isOpen_Ioo.preimage (continuous_norm.comp Complex.continuous_exp)
  have he : G ∘ Complex.exp =ᶠ[𝓝 x] F := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact band_eq hper (log_in_band hj hy) hy (Complex.exp_log (Complex.exp_ne_zero y))
  have h := hg.hasDerivAt.comp x (Complex.hasDerivAt_exp x)
  have h' := (hD x hx).hasDerivAt.sub ((hasDerivAt_id' x).const_mul a)
  have hu := (h.congr_of_eventuallyEq he.symm).unique h'
  change Complex.exp x * deriv G (Complex.exp x) + a = _
  rw [mul_comm,hu,mul_one,sub_add_cancel]

theorem euler_Y (hp : 1 < p) (hL : LambdaLog true L) (hx : x ∈ band (innerRadius (K p))) :
    euler (Y p L) (Complex.exp x) + p = deriv (fun t => L (ofComplex (τ p t))) x :=
  euler_descend (D := chartLog p L) (Real.exp_pos _) hx
    (fun _ ht => chartLog_holo hp hL ht) (fun _ ht => chartLog_shift hp hL ht)

theorem euler_Z (hp : 1 < p) (hM : LambdaLog false M) (hx : x ∈ band (innerRadius (K p))) :
    euler (Z p M) (Complex.exp x) + 1 = deriv (fun t => M (ofComplex (τ p t))) x := by
  have h := euler_descend (D := chartLog p M) (a := (↑(1:ℕ):ℂ)) (Real.exp_pos _) hx
    (fun _ ht => chartLog_holo hp hM ht) (fun _ ht => chartLog_shift hp hM ht)
  simp only [Nat.cast_one,one_mul] at h
  exact h

theorem euler_ZY (hp : 1 < p) (hL : LambdaLog true L) (hM : LambdaLog false M)
    (hx : x ∈ band (innerRadius (K p))) :
    euler (fun w => Z p M w - Y p L w) (Complex.exp x) + (1-p) =
      deriv (fun t => M (ofComplex (τ p t))) x - deriv (fun t => L (ofComplex (τ p t))) x := by
  rw [← euler_Y hp hL hx,← euler_Z hp hM hx]
  unfold euler
  change Complex.exp x * deriv (Z p M - Y p L) (Complex.exp x) + _ = _
  rw [deriv_sub ((model_Z hp hM).1 _ hx) ((model_Y hp hL).1 _ hx)]
  ring

end Goldberg.Annular
