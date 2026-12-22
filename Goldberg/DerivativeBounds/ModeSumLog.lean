import Goldberg.DerivativeBounds.ModeSumAction
import Goldberg.DerivativeBounds.ModeSumPeriod
import Goldberg.Monodromy.OuterLiftIndex

/-! The fixed modular functions and their single-valued logarithmic factors.
Choose only two logarithms on ℍ. The same choice works for every p. -/
noncomputable section
namespace Goldberg.Annular
open Outer Words UpperHalfPlane Set
open BelgianChocolate.ModularLambdaRatio
open scoped Topology

def cover (p : ℕ) (w : ℂ) : ℂ := lambdaRatio (ofComplex (τ p (Complex.log w)))
def chartLog (p : ℕ) (L : C(ℍ,ℂ)) (x : ℂ) : ℂ := L (ofComplex (τ p x))
def Y (p : ℕ) (L : C(ℍ,ℂ)) (w : ℂ) : ℂ := chartLog p L (Complex.log w) - p * Complex.log w
def Z (p : ℕ) (L : C(ℍ,ℂ)) (w : ℂ) : ℂ := chartLog p L (Complex.log w) - Complex.log w

variable {p : ℕ} {b : Bool} {L : C(ℍ,ℂ)} {x : ℂ}

theorem log_holo (hL : LambdaLog b L) (hx : 0 < x.im) :
    DifferentiableAt ℂ (fun z => L (ofComplex z)) x := by
  have hc : ContinuousAt (fun z => L (ofComplex z)) x :=
    L.continuous.continuousAt.comp (mdifferentiableAt_ofComplex hx).continuousAt
  let P := lambdaRatio ∘ ofComplex
  have hd : DifferentiableOn ℂ P upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  have hd' := hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds
    (show x ∈ upperHalfPlaneSet from hx))
  have he : Complex.exp ∘ (fun z => L (ofComplex z)) =ᶠ[𝓝 x]
      (fun z => if b then P z else 1 - P z) := by
    filter_upwards with z
    rw [Function.comp_apply,hL]
    rfl
  have hp : DifferentiableAt ℂ (fun z => if b then P z else 1 - P z) x := by
    cases b
    · exact hd'.const_sub 1
    exact hd'
  exact (HasDerivAt.of_comp_left hc (Complex.hasDerivAt_exp _) hp.hasDerivAt
    (Complex.exp_ne_zero _) he).differentiableAt

theorem chartLog_holo (hp : 1 < p) (hL : LambdaLog b L) (hx : x ∈ band (innerRadius (K p))) :
    DifferentiableAt ℂ (chartLog p L) x :=
  (log_holo hL (τ_im hp hx)).comp x (τ_holo hp hx)

theorem chartLog_shift (hp : 1 < p) (hL : LambdaLog b L) (hx : x ∈ band (innerRadius (K p))) :
    chartLog p L (x + period) - chartLog p L x = ((if b then p else 1 : ℕ):ℂ)*period := by
  rw [chartLog,chartLog,τ_shift hp hx,standardSL,hL.word]
  cases b <;> simp [standardRuns,runSums]

theorem model_Y (hp : 1 < p) (hL : LambdaLog true L) :
    ModelLog (cover p) p (innerRadius (K p)) (Y p L) := by
  apply modelLog_of_band (D := chartLog p L) (Real.exp_pos _)
    (fun _ hx => chartLog_holo hp hL hx) (fun _ hx => chartLog_shift hp hL hx)
  intro w _
  exact hL _

theorem model_Z (hp : 1 < p) (hL : LambdaLog false L) :
    ModelLog (swap (cover p)) 1 (innerRadius (K p)) (Z p L) := by
  have h : ModelLog (swap (cover p)) 1 (innerRadius (K p))
      (fun w => chartLog p L (Complex.log w) - (↑(1:ℕ) : ℂ) * Complex.log w) :=
    modelLog_of_band (D := chartLog p L) (Real.exp_pos _)
      (fun _ hx => chartLog_holo hp hL hx) (fun _ hx => chartLog_shift hp hL hx)
      (fun _ _ => hL _)
  unfold Z
  simp only [Nat.cast_one,one_mul] at h
  exact h

theorem cover_eval (hp : 1 < p) (hx : x ∈ band (innerRadius (K p))) :
    cover p (Complex.exp x) = lambdaRatio (ofComplex (τ p x)) := by
  obtain ⟨L,hL⟩ := lambda_log_exists true
  let D (z : ℂ) := chartLog p L z - p * z
  have hper (z : ℂ) (hz : z ∈ band (innerRadius (K p))) : D (z + period) = D z := by
    have h : chartLog p L (z+period) - chartLog p L z = p * period := chartLog_shift hp hL hz
    dsimp only [D]
    rw [sub_eq_iff_eq_add.mp h,mul_add]
    ring
  have h := band_eq hper (log_in_band (Real.exp_pos _) hx) hx
    (Complex.exp_log (Complex.exp_ne_zero _))
  rw [(model_Y hp hL).2 _ hx]
  change _ * Complex.exp (D _) = _
  rw [h]
  dsimp only [D]
  rw [Complex.exp_sub,Complex.exp_nat_mul,mul_div_cancel₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]
  exact hL _

end Goldberg.Annular
